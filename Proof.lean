/-
Copyright 2026 Qin Zhao (Drag0ndddd1118).
Licensed under the Apache License, Version 2.0 (see LICENSE).

Top-level verification entry point for JSP-000395 (Erdős Problem #488).
-/
import JSP395

/-- Complete negative resolution of Erdős's 1961 `< 2` conjecture (`FormalConjectures` target). -/
theorem jsp_000395_erdos488_disproved : ¬ Erdos488.Erdos488Prop :=
  JSP395.not_erdos_488

/-- Complete resolution of JSP-000395 over `ℝ`: interval density ratios `m_A(m) / m_A(n)` for
`m > n ≥ max A` are unbounded above across finite integer sets `A ⊂ ℕ \ {0, 1}`. -/
theorem jsp_000395_unbounded_real (X : ℝ) :
    ∃ (A : Finset ℕ) (n m : ℕ),
      A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
      n < m ∧ A.max = (n : WithBot ℕ) ∧
      0 < JSP395.multipleDensityReal A n ∧
      X * JSP395.multipleDensityReal A n < JSP395.multipleDensityReal A m :=
  JSP395.bloom_unbounded_density_ratio_real X

/-- Equivalent non-existence of any universal constant `c ∈ ℝ` bounding `m_A(m) ≤ c * m_A(n)`. -/
theorem jsp_000395_no_universal_constant :
    ¬ ∃ c : ℝ, ∀ (A : Finset ℕ), A.Nonempty → 0 ∉ A → 1 ∉ A →
      ∀ n m : ℕ, n < m → A.max ≤ (n : WithBot ℕ) →
        JSP395.multipleDensityReal A m ≤ c * JSP395.multipleDensityReal A n :=
  JSP395.no_universal_interval_density_constant

/-- Sharp positive bound `m_{a}(m) < 2 * m_{a}(n)` in the singleton regime `|A| = 1`. -/
theorem jsp_000395_singleton_lt_two {a n m : ℕ} (ha : 2 ≤ a) (han : a ≤ n) (hnm : n < m) :
    JSP395.multipleDensity {a} m < 2 * JSP395.multipleDensity {a} n :=
  JSP395.singleton_density_lt_two ha han hnm

#print axioms jsp_000395_erdos488_disproved
#print axioms jsp_000395_unbounded_real
#print axioms jsp_000395_no_universal_constant
#print axioms jsp_000395_singleton_lt_two
#print axioms JSP395.singleton_constant_two_sharp
#print axioms JSP395.primorial_sq_le_four_two_pow_totient_sq
#print axioms JSP395.bloom_unbounded_density_ratio
#print axioms JSP395.bloom_unbounded_density_quotient
