module

public import Quota.Minimum.Coverage

/-!
# Why a maximal labeling survives every prefix test

Compare rows by (number of neighbours, row bits), then compare sequences
lexicographically. Both swaps used to restrict the next row and arbitrary
permutations supplied by a skip are changes of labeling, not graph edits.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

noncomputable section

structure Permutes (n : ℕ) (f : ℕ → ℕ) : Prop where
  within : ∀ i < n, f i < n
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j

def exchange (x y i : ℕ) := if i = x then y else if i = y then x else i

theorem perm_id (n : ℕ) : Permutes n id :=
  ⟨fun _ h => h, fun _ _ _ _ h => h⟩

theorem perm_exchange {x y n : ℕ} (hx : x < n) (hy : y < n) :
    Permutes n (exchange x y) := by
  constructor
  · intro i hi
    unfold exchange
    split <;> [exact hy; split <;> assumption]
  · intro i hi j hj eq
    unfold exchange at eq
    split_ifs at eq <;> omega

theorem perm_of_check {size code width : ℕ} (ok : permutation width size code = true) :
    Permutes size (field width code) := by
  have check (i) (hi : i < size) := every_iff.mp ok i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, every_iff, bne_iff_ne] at check
  refine ⟨fun i hi => (check i hi).1, ?_⟩
  intro i hi j hj eq
  rcases Nat.lt_trichotomy i j with less | same | more
  · exact ((check j hj).2 i less eq).elim
  · exact same
  · exact ((check i hi).2 j more eq.symm).elim

def extendPerm (k : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < k then f i else i

theorem Permutes.extend {k n : ℕ} {f : ℕ → ℕ} (perm : Permutes k f) (bound : k ≤ n) :
    Permutes n (extendPerm k f) := by
  constructor
  · intro i hi
    unfold extendPerm
    split
    · exact (perm.within _ ‹_›).trans_le bound
    · exact hi
  · intro i hi j hj eq
    unfold extendPerm at eq
    split at eq <;> split at eq
    · exact perm.inj _ ‹_› _ ‹_› eq
    · have := perm.within i (by assumption)
      omega
    · have := perm.within j (by assumption)
      omega
    · exact eq

def changeRow (a : ℕ) (rows rowOrder colOrder : ℕ → ℕ) (j : ℕ) : ℕ :=
  word a fun i => (rows (rowOrder j)).testBit (colOrder i)

def priority (a x : ℕ) := weight a x * 2^a + x

def Greatest (a b : ℕ) (rows : ℕ → ℕ) : Prop :=
  ∀ rowOrder colOrder, Permutes b rowOrder → Permutes a colOrder →
    ∀ j < b, (∀ k < j, changeRow a rows rowOrder colOrder k = rows k) →
      priority a (changeRow a rows rowOrder colOrder j) ≤ priority a (rows j)

structure Normal (a b : ℕ) (rows : ℕ → ℕ) : Prop where
  valid : ∀ i < b, rows i < 2^a
  degree : ∀ i < b, weight a (rows i) ≤ 5
  rigid : a = b+2 → ∀ i < a, 2 ≤ weight b (column a b (pack a rows b) i)
  greatest : Greatest a b rows

variable {a b d i : ℕ} {rows : ℕ → ℕ}

theorem word_identity {x : ℕ} (bound : x < 2^a) :
    word a (fun i => x.testBit i) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lt : j < a
  · simp [word_bit, lt]
  · have big : x < 2^j := lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
    simp [word_bit, lt, Nat.testBit_lt_two_pow big]

private theorem priority_weight {x y : ℕ} (bound : y < 2^a)
    (le : priority a x ≤ priority a y) : weight a x ≤ weight a y := by
  unfold priority at le
  by_contra larger
  have more := Nat.mul_le_mul_right (2^a) (show weight a y + 1 ≤ weight a x by omega)
  rw [Nat.succ_mul] at more
  omega

theorem Normal.ceiling (h : Normal a b rows) (hd : d < b) :
    weight a (rows d) ≤ ceiling a d (pack a rows d) := by
  cases d with
  | zero => exact h.degree 0 hd
  | succ d =>
    let swap := exchange d (d+1)
    have renamedRow (k : ℕ) (hk : k < b) (dest : swap k < b) :
        changeRow a rows swap id k = rows (swap k) := word_identity (h.valid _ dest)
    have prev (k) (hk : k < d) : changeRow a rows swap id k = rows k := by
      have eq : swap k = k := by simp [swap, exchange, show k ≠ d by omega,
        show k ≠ d+1 by omega]
      rw [renamedRow k (by omega) (by omega), eq]
    have le := h.greatest swap id (perm_exchange (by omega) hd) (perm_id a)
      d (by omega) prev
    have eq : swap d = d+1 := by simp [swap, exchange]
    rw [renamedRow d (by omega) (by omega), eq] at le
    have valid := fun k (hk : k < d+1) => h.valid k (by omega)
    change weight a (rows (d+1)) ≤ weight a (field a (pack a rows (d+1)) d)
    rw [read_pack valid d (by omega)]
    exact priority_weight (h.valid d (by omega)) le

private theorem lt_at_bit {x y i : ℕ} (zero : x.testBit i = false)
    (one : y.testBit i = true) (same : ∀ j > i, x.testBit j = y.testBit j) : x < y := by
  have high : x / 2^(i+1) = y / 2^(i+1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← Nat.testBit_add, ← Nat.testBit_add]
    exact same _ (by omega)
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at high
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at zero
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at one
  by_contra wrong
  have := Nat.div_le_div_right (c := 2^i) (show y ≤ x by omega)
  omega

private theorem count_tail {x y start stop : ℕ}
    (lo : start ≤ stop) (same : ∀ j ≥ start, x.testBit j = y.testBit j)
    (eq : countBits start x = countBits start y) : countBits stop x = countBits stop y := by
  induction stop with
  | zero =>
    obtain rfl : start = 0 := by omega
    exact eq
  | succ k ih =>
    by_cases h : start = k+1
    · exact h ▸ eq
    · rw [count_succ, count_succ, ih (by omega), same k (by omega)]

private theorem swap_improves {x : ℕ} (boundX : x < 2^a) (lt : i+1 < a)
    (old : x.testBit i = true) (new : x.testBit (i+1) = false) :
    priority a x < priority a (word a fun j => x.testBit (exchange i (i+1) j)) := by
  let y := word a fun j => x.testBit (exchange i (i+1) j)
  have bound := word_lt a (fun j => x.testBit (exchange i (i+1) j))
  have unchanged (j : ℕ) (first : j ≠ i) (second : j ≠ i+1) (inRange : j < a) :
      y.testBit j = x.testBit j := by
    simp [y, word_bit, inRange, exchange, first, second]
  have top (j) (hj : j ≥ i+2) : y.testBit j = x.testBit j := by
    by_cases inside : j < a
    · exact unchanged j (by omega) (by omega) inside
    · have high : y < 2^j := lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow high]
      exact (Nat.testBit_lt_two_pow (x := x) (i := j)
        (lt_of_lt_of_le boundX (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  have low : y.testBit i = false := by
    simp [y, word_bit, exchange, new, show i < a by omega]
  have high : y.testBit (i+1) = true := by simp [y, word_bit, exchange, old, lt]
  have better := lt_at_bit new high (fun j h => (top j (by omega)).symm)
  have same : weight a y = weight a x := by
    have early : weight i y = weight i x :=
      weight_congr (fun j hj => unchanged j (by omega) (by omega) (by omega))
    rw [weight_eq, weight_eq] at early ⊢
    apply count_tail (start := i+2) (by omega) top
    simp only [count_succ, early, low, high, new, old]
    simp
  change priority a x < priority a y
  unfold priority
  rw [same]
  omega

theorem Normal.tied (h : Normal a b rows) (hd : d < b) (lt : i+1 < a)
    (tie : column a d (pack a rows d) (i+1) = column a d (pack a rows d) i)
    (chosen : (rows d).testBit i = true) : (rows d).testBit (i+1) = true := by
  have prev (j) (hj : j < d) :
      changeRow a rows id (exchange i (i+1)) j = rows j := by
    have agree := congrArg (fun z : ℕ => z.testBit j) tie
    have valid := fun k (hk : k < d) => h.valid k (by omega)
    simp only [column_bit valid _ _ hj] at agree
    have eq : (fun k => (rows j).testBit (exchange i (i+1) k)) =
        (fun k => (rows j).testBit k) := by
      funext k
      unfold exchange
      split
      · subst k; exact agree
      · split
        · subst k; exact agree.symm
        · rfl
    unfold changeRow
    simp only [id_eq, eq]
    exact word_identity (h.valid _ (by omega))
  have le := h.greatest id _ (perm_id b) (perm_exchange (x := i) (by omega) lt) d hd prev
  by_contra missing
  exact (swap_improves (h.valid d hd) lt chosen (Bool.eq_false_iff.mpr missing)).not_ge le

private theorem count_extend (x : ℕ) {k : ℕ} (le : k ≤ b) :
    countBits b x ≤ countBits k x + (b-k) := by
  induction b with
  | zero => simp [countBits]
  | succ b ih =>
    by_cases eq : k = b+1
    · simp [eq]
    · have := ih (by omega)
      rw [count_succ]
      split <;> omega

theorem Normal.mandatory (h : Normal a b rows) (hd : d < b) (hi : i < a)
    (central : a = b+2)
    (tight : weight d (column a d (pack a rows d) i) + (b-d) ≤ 2) :
    (rows d).testBit i = true := by
  let col := column a b (pack a rows b) i
  have past : weight d (column a d (pack a rows d) i) = weight d col := by
    apply weight_congr
    intro j hj
    rw [column_bit (fun k (hk : k < d) => h.valid k (by omega)) _ _ hj]
    exact (column_bit h.valid _ _ (show j < b by omega)).symm
  rw [past, weight_eq] at tight
  have many : 2 ≤ weight b col := h.rigid central i hi
  rw [weight_eq] at many
  have total := count_extend col (show d+1 ≤ b by omega)
  have bit : col.testBit d = (rows d).testBit i := column_bit h.valid i d hd
  rw [count_succ, bit] at total
  split at total <;> first | assumption | omega

theorem Normal.guard_ok (h : Normal a b rows) (small : a ≤ 12)
    (hd : d < b) (hi : i < a) :
    (guards a b d (pack a rows d) i).testBit (rows d) = true := by
  have valid := h.valid d hd
  simp only [Sidep.Quota.Minimum.guards, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne]
  split
  · rename_i forced
    rw [stripe_bit small hi valid]
    exact h.mandatory hd hi forced.1 forced.2
  · split
    · rename_i tie
      cases i with
      | zero => exact (tie.1 rfl).elim
      | succ i =>
        rw [Nat.testBit_or, Nat.testBit_xor, universe_bit valid, stripe_bit small hi valid,
          stripe_bit small (by omega) valid]
        by_cases old : (rows d).testBit i = true
        · simp [h.tied hd hi tie.2 old]
        · simp [old]
    · exact universe_bit valid

theorem Normal.allowed (h : Normal a b rows) (small : a ≤ 12) (hd : d < b) :
    (allowed a b d (pack a rows d)).testBit (rows d) = true := by
  suffices all : ∀ count ≤ a, (restrictRows a b d (pack a rows d) count).testBit (rows d) = true from
    all a le_rfl
  intro count hc
  induction count with
  | zero => exact (below_total small (h.valid d hd) _).mpr (Nat.lt_succ_of_le (h.ceiling hd))
  | succ k ih =>
    change (restrictRows a b d (pack a rows d) k &&& guards a b d (pack a rows d) k).testBit
      (rows d) = true
    rw [Nat.testBit_and, ih (by omega), h.guard_ok small hd hc]
    rfl

theorem Normal.no_skip (h : Normal a b rows) (hd : d < b) (witness : ℕ) :
    canSkip a (d+1) (pack a rows (d+1)) witness ≠ true := by
  intro skip
  simp only [canSkip, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at skip
  obtain ⟨⟨⟨⟨⟨first, rowCheck⟩, colCheck⟩, unchanged⟩, equal⟩, improved⟩ := skip
  let j := witness &&& 15
  let rowOrder := extendPerm (d+1) (field 3 (witness >>> 4))
  let colOrder := field 4 (witness >>> 20)
  have prefixValid := fun k (hk : k < d+1) => h.valid k (by omega)
  have perm := perm_of_check rowCheck
  have same (i : ℕ) (hi : i < d+1) :
      changeRow a rows rowOrder colOrder i =
        renamed a (pack a rows (d+1)) (witness >>> 4) (witness >>> 20) i := by
    unfold changeRow renamed
    rw [read_pack prefixValid _ (perm.within i hi)]
    simp [rowOrder, extendPerm, hi, colOrder]
  have prev (k) (hk : k < j) : changeRow a rows rowOrder colOrder k = rows k := by
    have before := hk.trans first
    rw [same _ before, beq_iff_eq.mp (every_iff.mp unchanged k hk), read_pack prefixValid k before]
  have le := h.greatest rowOrder colOrder (perm.extend hd) (perm_of_check colCheck)
    j (first.trans_le hd) prev
  rw [← read_pack prefixValid j first, same j first] at le
  unfold priority at le
  rw [equal] at le
  unfold j at le
  omega

theorem Normal.survives (h : Normal a b rows) (small : a ≤ 12) : Survives a b rows :=
  ⟨h.valid, fun _ hd => h.allowed small hd, fun _ hd => h.no_skip hd⟩

end

end Sidep.Quota.Minimum
