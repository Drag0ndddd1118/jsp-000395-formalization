/-
Copyright 2026 Qin Zhao (Drag0ndddd1118).
Licensed under the Apache License, Version 2.0 (see LICENSE).

Formal problem definitions for JSP-000395 (Erdős Problem #488), aligned with
`FormalConjectures/ErdosProblems/488.lean` (Apache-2.0, Google DeepMind).
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos488

/-- Exact statement of Erdős Problem 488 as formalized in
`FormalConjectures/ErdosProblems/488.lean`. -/
def Erdos488Prop : Prop :=
  ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n

end Erdos488

namespace JSP395

/-- Set of positive integers divisible by at least one element of `A`. -/
def multiplesSet (A : Finset ℕ) : Set ℕ :=
  {n ≥ 1 | ∃ a ∈ A, a ∣ n}

/-- Decidable finite count `|{1 ≤ k ≤ x : ∃ a ∈ A, a ∣ k}|`. -/
def multipleCount (A : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun k => ∃ a ∈ A, a ∣ k)).card

/-- Rational density `m_A(x) = |{1 ≤ k ≤ x : ∃ a ∈ A, a ∣ k}| / x`. -/
def multipleDensity (A : Finset ℕ) (x : ℕ) : ℚ :=
  (multipleCount A x : ℚ) / (x : ℚ)

lemma multipleCount_eq_classical_card (A : Finset ℕ) (x : ℕ) :
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    @Finset.card ℕ ((Finset.Icc 1 x).filter (fun k => @Membership.mem ℕ (Set ℕ) _ B k)) =
      multipleCount A x := by
  classical
  unfold multipleCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  change (1 ≤ k ∧ k ≤ x) ∧ (k ≥ 1 ∧ ∃ a ∈ A, a ∣ k) ↔ (1 ≤ k ∧ k ≤ x) ∧ ∃ a ∈ A, a ∣ k
  constructor
  · rintro ⟨hk, _, h⟩
    exact ⟨hk, h⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, hk.1, h⟩

end JSP395
