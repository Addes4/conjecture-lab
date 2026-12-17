module

public import Quota.Minimum.Extremal

/-!
# Parallel truth tables

A vertex set on `n` positions is a natural below `2^n`. A collection of
such sets is itself a bit mask; bit `z` speaks about the vertex set `z`.
The operations below never enumerate the colourings of a graph.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

noncomputable section

def full (n : ℕ) := 2 ^ n - 1

def every (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i rest => p i && rest) n

def word (n : ℕ) (p : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i rest => rest ||| (if p i then 2 ^ i else 0)) n

def countBits (n z : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i rest => rest + (if z.testBit i then 1 else 0)) n

/-- Count successive groups of two, then four bits. -/
def packedCount (z : ℕ) :=
  let pairs := (z &&& 0x555) + ((z >>> 1) &&& 0x555)
  let groups := (pairs &&& 0x333) + ((pairs >>> 2) &&& 0x333)
  (groups &&& 15) + ((groups >>> 4) &&& 15) + (groups >>> 8)

def weight (n z : ℕ) : ℕ :=
  if n ≤ 12 then packedCount (full n &&& z) else countBits n z

def field (width code index : ℕ) := (code >>> (width * index)) &&& full width

def universeMask (n : ℕ) := full (2 ^ n)

/-- A periodic stripe alternates runs of `2^i` zero and one bits. -/
def stripe (n i : ℕ) : ℕ :=
  if i < n then universeMask n ^^^ (universeMask n / (2 ^ (2 ^ i) + 1))
  else 0

/-- Force a numeric argument before reducing a shared table. -/
def force (arg : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun i _ => f (i+1)) arg

/-- Rows that hit the first `k` positions selected by `s` fewer than
`limit` times. The table has `2^n` bits, irrespective of `k`. -/
def belowAux (n s k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun limit => if limit == 0 then 0 else universeMask n)
    (fun i rest limit =>
      if limit == 0 then 0
      else if i < limit - 1 then universeMask n
      else if s.testBit i then
        rest (limit-1) ||| ((universeMask n ^^^ stripe n i) &&& rest limit)
      else rest limit) k

def below (n s limit : ℕ) :=
  force s (fun z => force limit (fun k => belowAux n z n k))

def parityAux (n k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i rest => rest ^^^ stripe n i) k

def oddMask (n : ℕ) := parityAux n n

/-- If `s` has at most `bound` bits, this table marks precisely the
regions in which `s` occupies a strict minority. -/
def minorities (n s limit : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i rest => rest |||
      (below n s (i+1) &&& (universeMask n ^^^ below n (full n) (2*i+1)))) (limit+1)

def sideB (a b : ℕ) := full (a+b) ^^^ full a

def wanted (a b : ℕ) := if a == b+2 then 1 else oddMask (a+b)

def serves (a b target : ℕ) : ℕ :=
  if a == b+2 then 1
  else universeMask (a+b) ^^^
    (minorities (a+b) (sideB a b) b ^^^ minorities (a+b) target (b+1))

end

end Sidep.Quota.Minimum
