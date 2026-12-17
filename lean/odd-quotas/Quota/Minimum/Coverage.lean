module

public import Quota.Minimum.Prefix
public import Quota.Minimum.Masks

/-! # Extracting a checked board for an arbitrary surviving sequence of rows -/

@[expose] public section

namespace Sidep.Quota.Minimum

def pack (a : ℕ) (rows : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => appendRow a d (pack a rows d) (rows d)

theorem pack_lt {a d : ℕ} {rows : ℕ → ℕ} (valid : ∀ j < d, rows j < 2^a) :
    pack a rows d < 2^(a*d) := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    have old := ih (fun i hi => valid i (by omega))
    rw [pack, appendRow]
    apply Nat.or_lt_two_pow
    · apply lt_of_lt_of_le old
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    · rw [Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(a*d))]
      exact Nat.mul_lt_mul_of_pos_right (valid d (by omega)) (Nat.two_pow_pos _)

theorem read_pack {a d : ℕ} {rows : ℕ → ℕ} (valid : ∀ j < d, rows j < 2^a)
    (j : ℕ) (hj : j < d) : field a (pack a rows d) j = rows j := by
  induction d with
  | zero => omega
  | succ d ih =>
    have earlier := fun i (hi : i < d) => valid i (by omega)
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < a
    · rw [field_bit, pack, appendRow, Nat.testBit_or, Nat.testBit_shiftLeft]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with last | prev
      · subst j
        have low : pack a rows d < 2^(a*d+i) :=
          lt_of_lt_of_le (pack_lt earlier) (Nat.pow_le_pow_right (by decide) (by omega))
        simp [hi, Nat.testBit_lt_two_pow low]
      · have lt : a*j+i < a*d := by
          have := Nat.mul_le_mul_left a prev
          rw [Nat.mul_succ] at this
          omega
        have e := congrArg (fun mask : ℕ => mask.testBit i) (ih earlier prev)
        simp only [field_bit, decide_eq_true hi, Bool.and_true] at e
        simp [hi, e, show ¬ a*j+i ≥ a*d by omega]
    · have lt : rows j < 2^i :=
        lt_of_lt_of_le (valid j hj) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [field_bit, hi, Nat.testBit_lt_two_pow lt]

theorem column_bit {a d : ℕ} {rows : ℕ → ℕ} (valid : ∀ j < d, rows j < 2^a)
    (i j : ℕ) (hj : j < d) :
    (column a d (pack a rows d) i).testBit j = (rows j).testBit i := by
  simp [column, word_bit, hj, read_pack valid j hj]

structure Survives (a b : ℕ) (rows : ℕ → ℕ) : Prop where
  valid : ∀ i < b, rows i < 2^a
  next : ∀ i < b, (allowed a b i (pack a rows i)).testBit (rows i) = true
  maximal : ∀ i < b, ∀ witness, canSkip a (i+1) (pack a rows (i+1)) witness ≠ true

variable {a b d matrix left : ℕ} {rows : ℕ → ℕ}

theorem Survives.scan (h : Survives a b rows) (t : Book)
    (checked : scan a b t d matrix left = true)
    (fixed : matrix = pack a rows d) (hit : d < b → left.testBit (rows d) = true) :
    ∃ program, board a b (pack a rows b) program = true := by
  induction t generalizing d matrix left with
  | done =>
    change (decide (d < b) && (left == 0)) = true at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
    have hn := hit checked.1
    simp [checked.2] at hn
  | leaf program =>
    change ((d == b) && board a b matrix program) = true at checked
    rw [Bool.and_eq_true, beq_iff_eq] at checked
    exact ⟨program, by simpa [fixed, checked.1] using checked.2⟩
  | row x skip sub rest ihsub ihrest =>
    let more := appendRow a d matrix x
    change (decide (d < b) && decide (x < 2^a) &&
      (if skip == 0 then scan a b sub (d+1) more (allowed a b (d+1) more)
       else canSkip a (d+1) more skip) &&
      scan a b rest d matrix (left &&& (universeMask a ^^^ 2^x))) = true at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨lt, _⟩, child⟩, tail⟩ := checked
    by_cases chosen : rows d = x
    · have eq : more = pack a rows (d+1) := by rw [pack, chosen, ← fixed]
      rw [eq] at child
      split at child
      · exact ihsub child rfl (h.next _)
      · exact (h.maximal _ lt _ child).elim
    · apply ihrest tail fixed
      intro _
      simp [Nat.testBit_and, Nat.testBit_xor, hit lt, universe_bit (h.valid d lt),
        Ne.symm chosen]

theorem Survives.covered (h : Survives a b rows) (proof : Seal a b d matrix left)
    (fixed : matrix = pack a rows d) (hit : d < b → left.testBit (rows d) = true) :
    ∃ program, board a b (pack a rows b) program = true := by
  induction proof with
  | check t ok => exact h.scan t ok fixed hit
  | union lt _ _ ihleft ihright =>
    specialize hit lt
    rw [Nat.testBit_or, Bool.or_eq_true] at hit
    exact hit.elim (fun l => ihleft fixed (fun _ => l)) (fun r => ihright fixed (fun _ => r))
  | @extend depth m x lt _ _ ih =>
    have picked := hit lt
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at picked
    have eq : appendRow a depth m x = pack a rows (depth+1) := by
      rw [pack, fixed, picked]
    apply ih eq
    rw [eq]
    exact h.next _

theorem complete_board (h : Survives a b rows) (proof : Complete a b) :
    ∃ program, board a b (pack a rows b) program = true :=
  h.covered proof rfl (h.next 0)

end Sidep.Quota.Minimum
