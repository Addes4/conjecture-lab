module

public import Quota.Minimum.Words

/-!
# Checking one crossing matrix

Positions `[0,a)` are the larger class, `[a,a+b)` its complement.
`matrix` has `b` consecutive fields of `a` bits each. Only the crossing
edges are known. For vertex `v`, bit `z` of `domains v` permits exactly
the set `z` of neighbours on its own side.

Each move proposes the *new* smaller class. To justify it on a region
the certificate has to handle every vertex that might reject the move.
For such a vertex it restricts the row to its rejecting values and tries
other moves. A separate continuation handles the remaining regions.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

noncomputable section

def column (a depth matrix i : ℕ) :=
  word depth (fun j => (field a matrix j).testBit i)

def crossing (a b matrix v : ℕ) :=
  if v < a then column a b matrix v <<< a else field a matrix (v-a)

def capacity (a b v r : ℕ) :=
  if a == b+2 then
    if v < a then min (5-r) (r-2) else 5-r
  else min (5-r) (r+1)

def caps (a b matrix v : ℕ) :=
  capacity a b v (weight (a+b) (crossing a b matrix v))

def blocked (a b matrix : ℕ) := word (a+b) (fun v => caps a b matrix v == 0)

def initially (a b matrix v : ℕ) : ℕ :=
  let n := a+b
  let other := if v < a then sideB a b else full a
  below n (full n) (caps a b matrix v + 1) &&&
    below n (other ||| blocked a b matrix ||| 2 ^ v) 1

def opposite (n target v : ℕ) : ℕ :=
  if target.testBit v then full n ^^^ target else target

def rejecting (n across target v : ℕ) : ℕ :=
  let others := opposite n target v
  let fixed := weight n (across &&& others)
  let r := weight n across
  let one := universeMask n ^^^ below n (full n) (2-r)
  let two := universeMask n ^^^ below n (full n) (4-r)
  if 2 ≤ fixed then 0
  else if fixed == 1 then two &&& below n others 1
  else (one &&& below n others 1) ||| (two &&& below n others 2)

/-- If all remaining rows at `v` agree on `j`, enforce the same answer
for `v` in the row at `j`. Only one round is needed for the certificates. -/
def narrow (n : ℕ) (domains : ℕ → ℕ) (v bad j : ℕ) : ℕ :=
  if j == v then bad
  else if bad &&& stripe n j == 0 then domains j &&& (universeMask n ^^^ stripe n v)
  else if bad &&& (universeMask n ^^^ stripe n j) == 0 then domains j &&& stripe n v
  else domains j

def rejected (a b matrix : ℕ) (domains : ℕ → ℕ) (target v : ℕ) :=
  domains v &&& rejecting (a+b) (crossing a b matrix v) target v

/-- Three optional branch addresses. A zero address claims an empty row.
Addresses and targets are untrusted; fuel rules out circular arguments. -/
def branchAddress (op v : ℕ) : ℕ :=
  if field 16 op 0 &&& 15 == v then (field 16 op 0) >>> 4
  else if field 16 op 1 &&& 15 == v then (field 16 op 1) >>> 4
  else if field 16 op 2 &&& 15 == v then (field 16 op 2) >>> 4
  else 0

def replay (a b matrix program : ℕ) :
    ℕ → (ℕ → ℕ) → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, domains, regions, pc =>
    if regions == 0 then true
    else if pc == 0 then !(every (a+b) (fun i => domains i != 0))
    else
      let op := field 72 program (pc-1)
      let target := field 12 op 0
      let portion := regions &&& serves a b target
      weight (a+b) target == b+1 &&
      every (a+b) (fun i =>
        let bad := rejected a b matrix domains target i
        bad == 0 ||
          replay a b matrix program fuel (narrow (a+b) domains i bad) portion
            (branchAddress (op >>> 24) i)) &&
      replay a b matrix program fuel domains (regions ^^^ portion) (field 12 op 1)

def board (a b matrix program : ℕ) : Bool :=
  replay a b matrix program 128 (initially a b matrix) (wanted a b) 1

end

end Sidep.Quota.Minimum
