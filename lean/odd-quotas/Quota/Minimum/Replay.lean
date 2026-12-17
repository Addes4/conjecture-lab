module

public import Quota.Minimum.Masks
public import Quota.Minimum.Verify

/-!
# Soundness of move certificates

Follow a single actual symmetric choice of the unknown rows and one
region. A failed move always has a rejecting row. Restriction to that
row's bad values cannot discard the actual choice, even after enforcing
reciprocity. This argument does not assume that the other values of a
domain can be simultaneously realized.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

def permits (n : ℕ) (inside domains : ℕ → ℕ) : Prop :=
  ∀ i < n, (domains i).testBit (inside i) = true

structure Internal (n : ℕ) (inside : ℕ → ℕ) : Prop where
  bound : ∀ i < n, inside i < 2^n
  symm : ∀ i < n, ∀ j < n, (inside i).testBit j = (inside j).testBit i

def accepts (a b matrix : ℕ) (inside : ℕ → ℕ) (target : ℕ) : Prop :=
  ∀ i < a+b,
    (rejecting (a+b) (crossing a b matrix i) target i).testBit (inside i) = false

variable {a b n matrix i z target bad : ℕ} {inside domains : ℕ → ℕ}

theorem permits.nonempty (present : permits n inside domains) :
    every n (fun j => domains j != 0) = true := by
  apply every_iff.mpr
  intro j hj
  have h := present j hj
  by_cases he : domains j = 0
  · simp [he] at h
  · simp [he]

theorem Internal.restrict (model : Internal n inside) (small : n ≤ 12)
    (present : permits n inside domains) (hi : i < n)
    (hit : bad.testBit (inside i) = true) :
    permits n inside (narrow n domains i bad) := by
  intro j hj
  by_cases eq : j = i
  · simpa [narrow, eq] using hit
  simp only [narrow, beq_iff_eq, eq, ↓reduceIte]
  split
  · rename_i empty
    have h := congrArg (fun mask : ℕ => mask.testBit (inside i)) empty
    simp only [Nat.testBit_and, hit, Bool.true_and, stripe_bit small hj (model.bound i hi),
      model.symm i hi j hj] at h
    simp [Nat.testBit_and, present j hj, Nat.testBit_xor, universe_bit (model.bound j hj),
      stripe_bit small hi (model.bound j hj), h]
  · split
    · rename_i empty
      have h := congrArg (fun mask : ℕ => mask.testBit (inside i)) empty
      simp [Nat.testBit_and, hit, Nat.testBit_xor, universe_bit (model.bound i hi),
        stripe_bit small hj (model.bound i hi), model.symm i hi j hj] at h
      simp [Nat.testBit_and, present j hj, stripe_bit small hi (model.bound j hj), h]
    · exact present j hj

theorem replay_sound (small : a+b ≤ 12) (model : Internal (a+b) inside)
    (program fuel pc regions : ℕ) (present : permits (a+b) inside domains)
    (question : regions.testBit z = true)
    (good : replay a b matrix program fuel domains regions pc = true) :
    ∃ target, weight (a+b) target = b+1 ∧ (serves a b target).testBit z = true ∧
      accepts a b matrix inside target := by
  induction fuel generalizing domains pc regions with
  | zero => simp [replay] at good
  | succ fuel ih =>
    have nonzero : regions ≠ 0 := by
      intro h
      simp [h] at question
    by_cases done : pc = 0
    · simp [replay, nonzero, done, present.nonempty] at good
    let op := field 72 program (pc-1)
    let candidate := field 12 op 0
    let portion := regions &&& serves a b candidate
    simp only [replay, beq_iff_eq, nonzero, done, ↓reduceIte, Bool.and_eq_true] at good
    obtain ⟨⟨size, children⟩, rest⟩ := good
    by_cases served : (serves a b candidate).testBit z = true
    · have part : portion.testBit z = true := by simp [portion, Nat.testBit_and, served, question]
      by_cases legal : accepts a b matrix inside candidate
      · exact ⟨candidate, size, served, legal⟩
      unfold accepts at legal
      obtain ⟨v, fails⟩ := not_forall.mp legal
      obtain ⟨hv, fails⟩ := not_forall.mp fails
      let blocked := rejected a b matrix domains candidate v
      have hit : blocked.testBit (inside v) = true := by
        simp [blocked, rejected, Nat.testBit_and, present v hv, fails]
      have nonempty : blocked ≠ 0 := by
        intro h
        simp [h] at hit
      have child := every_iff.mp children v hv
      rw [Bool.or_eq_true, beq_iff_eq] at child
      exact ih _ _ (model.restrict small present hv hit) part (child.resolve_left nonempty)
    · have leftover : (regions ^^^ portion).testBit z = true := by
        simp [Nat.testBit_xor, portion, Nat.testBit_and, question, served]
      exact ih _ _ present leftover rest

theorem reject_iff (small : n ≤ 12) (hz : z < 2^n)
    (across : ℕ) (degree : weight n across + weight n z ≤ 5) :
    (rejecting n across target i).testBit z = false ↔
      (weight n across + weight n z) / 2 ≤
        weight n (across &&& opposite n target i) + weight n (z &&& opposite n target i) := by
  unfold rejecting
  dsimp only
  split
  · simp
    omega
  · split <;>
      rw [← Bool.not_eq_true] <;>
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
        at_least small hz, below_iff small hz, beq_iff_eq] at * <;> omega

theorem board_sound (small : a+b ≤ 12) (model : Internal (a+b) inside)
    (present : permits (a+b) inside (initially a b matrix))
    (hz : z < 2^(a+b)) (odd : Odd (weight (a+b) z))
    {program : ℕ} (good : board a b matrix program = true) :
    ∃ target, weight (a+b) target = b+1 ∧ accepts a b matrix inside target ∧
      (a = b+2 ∨ (weight (a+b) (z &&& sideB a b) ≤ weight (a+b) z / 2 ↔
        weight (a+b) (z &&& target) ≤ weight (a+b) z / 2)) := by
  by_cases centre : a = b+2
  · have h : (wanted a b).testBit 0 = true := by simp [wanted, centre]
    obtain ⟨t, sz, _, ok⟩ := replay_sound small model program 128 1 _ present h good
    exact ⟨t, sz, ok, .inl centre⟩
  · have h : (wanted a b).testBit z = true := by
      simpa [wanted, centre] using (oddMask_iff small hz).mpr odd
    obtain ⟨t, sz, served, ok⟩ := replay_sound small model program 128 1 _ present h good
    refine ⟨t, sz, ok, .inr ?_⟩
    rw [← minority_odd small hz odd (weight_sideB a b), ← minority_odd small hz odd sz]
    simp [serves, centre, Nat.testBit_xor, universe_bit hz] at served
    rw [served]

end Sidep.Quota.Minimum
