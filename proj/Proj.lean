import Mathlib.Data.Nat.Basic
import Mathlib.Tactic


-- example
#check 2+2=4
#eval 2+2

def f(x : ℕ ) :=
  x+3

def fermatsLastTheorem :=
  ∀ x y z n : ℕ, n > 2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 → x^n + y^n != z^n

#check f
