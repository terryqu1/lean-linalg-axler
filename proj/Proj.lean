import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

-- "Mathematics in Lean" documentation examples
-- examples from online mathlib documentation to familiarize with mathlib library
#check 2+2=4
#eval 2+2

def f(x : ℕ ) :=
  x+3

def fermatsLastTheorem :=
  ∀ x y z n : ℕ, n > 2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 → x^n + y^n != z^n

#check f

variable {α : Type*}
variable (s t u : Set α)
open Set

-- sets
example (h: s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  rw [subset_def, inter_def, inter_def]
  rw [subset_def] at h
  simp only [mem_setOf]
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  simp only [subset_def, mem_inter_iff] at *
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

--
example (a b c d e f : ℝ) (h: b * c = e * f) : a * b * c * d = a * e * f * d := by
  rw [mul_assoc a b c]
  rw [h]
  rw [mul_assoc a e f]

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc a b c]
  rw [mul_comm a b]
  rw [mul_assoc b a c]

example (a b c d : ℝ) (hyp : c = b * a - d) (hyp' : d = a * b) : c = 0 := by
  rw [mul_comm a b] at hyp'
  rw [← hyp'] at hyp
  rw [sub_self] at hyp
  exact hyp

variable (a b c d : ℝ)

example : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  rw [mul_add, add_mul, add_mul]
  rw [add_assoc (a*c) (a*d) (b*c)]
  rw [add_comm (a*d) (b*c)]
  rw [add_assoc (a*c) (b*c+a*d)]
  rw [add_assoc (b*c) (a*d) (b*d)]
  rw [add_assoc]

example : (a + b) * (c + d) = a * c + a * d + b * c + b * d :=
  calc
    (a + b) * (c + d) = a * (c + d) + b * (c + d) := by
      rw [add_mul]
    _ = a * c + a * d + b * c + b * d := by
      rw [mul_add, mul_add, add_assoc, add_assoc, add_assoc]

example (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  calc
    (a + b) * (a - b) = a * (a - b) + b * (a - b) := by
      rw [add_mul]
    _ = a * a - a * b + b * a - b * b := by
      rw [mul_sub, mul_sub, add_sub]
    _ = a ^ 2 - b ^ 2 := by
      rw [← pow_two a, ← pow_two b]
      rw [mul_comm b a]
      simp

#check pow_two a
#check mul_sub a b c
#check add_mul a b c
#check add_sub a b c
#check sub_sub a b c
#check add_zero a
