module

public import Quota.Minimum.Verify

/-!
# Exhaustive coverage, with certificates for discarded prefixes

At each stage the next row must be no heavier than its predecessor.
Within a tie of previous column signatures its ones come last. In the
central case a column must still have room to reach degree two.

An optional skip supplies permutations of the rows of the prefix and
of all columns, and an index witnessing a strict lexicographic improvement.
The checker needs neither a graph isomorphism library nor a test for the
uniqueness of representatives.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

noncomputable section

def appendRow (a depth matrix row : ℕ) :=
  matrix ||| (row <<< (a*depth))

def ceiling (a depth matrix : ℕ) :=
  if depth == 0 then 5 else weight a (field a matrix (depth-1))

def guards (a b depth matrix i : ℕ) :=
  let hits := column a depth matrix i
  let mandatory := a == b+2 && decide (weight depth hits + (b-depth) ≤ 2)
  let tied := i != 0 && hits == column a depth matrix (i-1)
  if mandatory then stripe a i
  else if tied then stripe a i ||| (universeMask a ^^^ stripe a (i-1))
  else universeMask a

def restrictRows (a b depth matrix count : ℕ) :=
  Nat.rec (motive := fun _ => ℕ)
    (below a (full a) (ceiling a depth matrix + 1))
    (fun i rest => rest &&& guards a b depth matrix i) count

def allowed (a b depth matrix : ℕ) := restrictRows a b depth matrix a

def permutation (width size code : ℕ) :=
  every size fun i =>
    decide (field width code i < size) &&
      every i (fun j => field width code j != field width code i)

def renamed (a matrix rows cols j : ℕ) :=
  let source := field a matrix (field 3 rows j)
  word a fun i => source.testBit (field 4 cols i)

def canSkip (a depth matrix witness : ℕ) :=
  let rows := witness >>> 4
  let cols := witness >>> 20
  let first := witness &&& 15
  let better := renamed a matrix rows cols first
  let original := field a matrix first
  decide (first < depth) &&
    permutation 3 depth rows && permutation 4 a cols &&
    every first (fun i => renamed a matrix rows cols i == field a matrix i) &&
    weight a better == weight a original && decide (original < better)

inductive Book where
  | done
  | leaf (program : ℕ)
  | row (value skip : ℕ) (sub rest : Book)

def scan (a b : ℕ) (t : Book) : ℕ → ℕ → ℕ → Bool :=
  Book.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun d _ remaining => decide (d < b) && remaining == 0)
    (fun program d matrix _ => d == b && board a b matrix program)
    (fun x skip _ _ sub rest d matrix remaining =>
      let more := appendRow a d matrix x
      decide (d < b) && decide (x < 2^a) &&
      (if skip == 0 then sub (d+1) more (allowed a b (d+1) more)
       else canSkip a (d+1) more skip) &&
      rest d matrix (remaining &&& (universeMask a ^^^ 2^x))) t

/-- The last two rules split large checks across separately verified
declarations. A split is an exact union of next-row masks. -/
inductive Seal (a b : ℕ) : ℕ → ℕ → ℕ → Prop where
  | check {d m left} (t : Book) (ok : scan a b t d m left = true) :
      Seal a b d m left
  | union {d m x y} (lt : d < b) (first : Seal a b d m x) (second : Seal a b d m y) :
      Seal a b d m (x ||| y)
  | extend {d m} (x : ℕ) (lt : d < b) (bound : x < 2^a)
      (sub : Seal a b (d+1) (appendRow a d m x) (allowed a b (d+1) (appendRow a d m x))) :
      Seal a b d m (2^x)

def Complete (a b : ℕ) := Seal a b 0 0 (allowed a b 0 0)

end

end Sidep.Quota.Minimum
