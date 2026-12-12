/-! Vendored from quantity-spec (QuantitySpec/Probes.lean, 0.10.0): the probes that state a limit value too large to write, computed here on the library's exact value. -/

namespace Spec.Probes

def digits (n : Nat) : Nat := Id.run do
  if n < 10 then return 1
  let mut k := Nat.log2 n * 30102 / 100000
  let mut p := 10 ^ (k + 1)
  while p ≤ n do
    p := p * 10
    k := k + 1
  return k + 1

/-- The p-adic valuation of a positive integer, by squaring: divide by `p^(2^i)` from the largest power that divides
(a quadratic loop of single divisions takes hours on a two-million-digit number). -/
def val (p : Nat) (n : Nat) : Nat := Id.run do
  if n == 0 || p < 2 then return 0
  let mut pows : Array Nat := #[]
  let mut q := p
  while n % q == 0 do
    pows := pows.push q
    q := q * q
  let mut x := n
  let mut k := 0
  let mut i := pows.size
  while i > 0 do
    i := i - 1
    if x % pows[i]! == 0 then
      x := x / pows[i]!
      k := k + 2 ^ i
  -- the descent leaves at most one more factor at each scale: finish with single divisions, few by construction
  while x % p == 0 do
    x := x / p
    k := k + 1
  return k

def powMod (b : Nat) (e : Nat) (m : Nat) : Nat := Id.run do
  if m == 1 then return 0
  let mut acc := 1
  let mut x := b % m
  let mut k := e
  while k > 0 do
    if k % 2 == 1 then acc := acc * x % m
    k := k / 2
    if k > 0 then x := x * x % m
  return acc

/-- The inverse of `a` modulo `m`, when `a` and `m` are coprime (extended Euclid). -/
def invMod (a m : Nat) : Option Nat := Id.run do
  let mut r0 : Int := m
  let mut r1 : Int := a % m
  let mut t0 : Int := 0
  let mut t1 : Int := 1
  while r1 != 0 do
    let q := r0 / r1
    (r0, r1) := (r1, r0 - q * r1)
    (t0, t1) := (t1, t0 - q * t1)
  if r0 != 1 then return none
  return some (t0 % (m : Int)).toNat

/-- `10^e mod m` for any integer `e`, when 10 is invertible modulo `m`. -/
def pow10Mod (e : Int) (m : Nat) : Option Nat :=
  if e ≥ 0 then some (powMod 10 e.toNat m) else (invMod (powMod 10 e.natAbs m) m)

/-- `⌊log₁₀ (a/b)⌋` for positive `a`, `b`, by comparison with a power of ten. -/
def floorLog10 (a b : Nat) : Int :=
  let m : Int := (digits a : Int) - digits b
  let ge (k : Int) : Bool := if k ≥ 0 then a ≥ b * 10 ^ k.toNat else a * 10 ^ k.natAbs ≥ b
  if ge m then m else m - 1

structure Probes where
  sign : Int
  order : Int
  leading : String
  nu2 : Int
  nu5 : Int
  unit2 : Nat
  unit5 : Nat
  lengthNum : Nat
  lengthDen : Nat
  residues : List (Nat × Option Nat)
  deriving BEq, Repr

def mod2 : Nat := 2 ^ 64
def mod5 : Nat := 5 ^ 28

/-- A signed residue `s·x/y mod m` with `y` invertible. -/
def signedMod (s : Int) (x y m : Nat) : Option Nat := do
  let yi ← invMod (y % m) m
  let r := x % m * yi % m
  pure (if s < 0 then (m - r) % m else r)

/-- The probes of `s · a·10^e / b`, `a`, `b` positive and coprime, `b` coprime to 10, `10^e` never expanded past what
the lengths need (only small powers are built). -/
def ofScaled (s : Int) (a b : Nat) (e : Int) (primes : List Nat) : Except String Probes := do
  if s != 1 && s != -1 then throw s!"probes: a sign is 1 or -1, not {s}"
  if a == 0 || b == 0 then throw "probes: zero is stated by equality, and a denominator is positive"
  if b % 2 == 0 || b % 5 == 0 then throw s!"probes: the denominator {b} is not coprime to 10"
  if Nat.gcd a b != 1 then throw "probes: a/b is not in lowest terms"
  if primes.any (· < 3) || primes.any (fun p => p == 5) then throw "probes: a published prime is never 2 or 5"
  pure <| Id.run do
  let i2 := val 2 a
  let i5 := val 5 a
  let L := floorLog10 a b
  -- the first 30 significant digits: ⌊a · 10^(29 − L) / b⌋
  let sh : Int := 29 - L
  let lead := if sh ≥ 0 then a * 10 ^ sh.toNat / b else a / (b * 10 ^ sh.natAbs)
  -- lowest terms: e ≥ 0, n = a·10^e and d = b; e < 0, the 2s and 5s of a cancel against 10^-e
  let (lenN, lenD) : Nat × Nat :=
    if e ≥ 0 then ((digits a - 1) + e.toNat, digits b - 1)
    else
      let k := e.natAbs
      let i := min i2 k
      let j := min i5 k
      let n := a / (2 ^ i * 5 ^ j)
      -- d = b · 2^(k−i) · 5^(k−j) = b · 10^(k − max i j) · (2^(j−i) or 5^(i−j))
      let small := b * 2 ^ (j - i) * 5 ^ (i - j)
      (digits n - 1, (digits small - 1) + (k - max i j))
  -- the unit parts: v / 2^ν₂ = a/2^i2 · 5^e / b (5 and b odd); v / 5^ν₅ = a/5^i5 · 2^e / b
  let p5 : Option Nat := if e ≥ 0 then some (powMod 5 e.toNat mod2) else invMod (powMod 5 e.natAbs mod2) mod2
  let p2 : Option Nat := if e ≥ 0 then some (powMod 2 e.toNat mod5) else invMod (powMod 2 e.natAbs mod5) mod5
  let u2 := (p5.bind fun f => signedMod s ((a / 2 ^ i2) % mod2 * f) b mod2).getD 0
  let u5 := (p2.bind fun f => signedMod s ((a / 5 ^ i5) % mod5 * f) b mod5).getD 0
  let res := primes.map fun p =>
    (p, if b % p == 0 then none else (pow10Mod e p).bind fun t => signedMod s (a % p * t) b p)
  ({ sign := s, order := e + L, leading := toString lead, nu2 := (i2 : Int) + e, nu5 := (i5 : Int) + e, unit2 := u2, unit5 := u5, lengthNum := lenN, lengthDen := lenD, residues := res } : Probes)

/-- The probes of a nonzero rational, computed on it directly (the reference the scaled form must agree with). -/
def ofRat (v : Rat) (primes : List Nat) : Probes :=
  let s : Int := if v < 0 then -1 else 1
  let n := v.num.natAbs
  let d := v.den
  let nu2 : Int := (val 2 n : Int) - val 2 d
  let nu5 : Int := (val 5 n : Int) - val 5 d
  let L := floorLog10 n d
  let sh : Int := 29 - L
  let lead := if sh ≥ 0 then n * 10 ^ sh.toNat / d else n / (d * 10 ^ sh.natAbs)
  let unit (p m : Nat) : Nat :=
    let k := val p n
    let kd := val p d
    (signedMod s ((n / p ^ k) % m) (d / p ^ kd) m).getD 0
  { sign := s, order := L, leading := toString lead, nu2, nu5, unit2 := unit 2 mod2, unit5 := unit 5 mod5,
    lengthNum := digits n - 1, lengthDen := digits d - 1,
    residues := primes.map fun p => (p, if d % p == 0 then none else signedMod s (n % p) d p) }


end Spec.Probes
