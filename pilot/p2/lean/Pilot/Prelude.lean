/-! Shared vocabulary for the reconstructed Prameya examples: money, percentages, rounding. -/

/-- Dollar amounts. `$24,200,000` is the literal `24200000`; cents are exact rationals. -/
abbrev Money := Rat

/-- `n percent` as a rate. -/
def pct (n : Rat) : Rat := n / 100

/-- "the minimum of a and b" / "the maximum of a and b". -/
def least (a b : Rat) : Rat := if a ≤ b then a else b
def greatest (a b : Rat) : Rat := if a ≤ b then b else a

/-- "rounded to the nearest" cent, halves up. -/
def roundCents (x : Rat) : Money := ((x * 100 + 1 / 2).floor : Int) / 100
