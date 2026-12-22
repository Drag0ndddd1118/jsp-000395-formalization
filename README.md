# JSP-000395 (Erdős Problem #488) — Complete Lean 4 Formalization

Complete, self-contained Lean 4 (`v4.34.1`) + Mathlib formalization resolving **JSP-000395** ([Erdős Problem #488](https://www.erdosproblems.com/488)):

> **Problem (Erdős, 1961 / JSP-000395).** *How do the densities of multiples of a given finite integer set compare across different intervals?*
>
> Specifically, for a finite nonempty set $A \subset \mathbb{N} \setminus \{0, 1\}$, let
> $$B(A) = \{k \ge 1 : \exists a \in A,\ a \mid k\}, \qquad m_A(x) = \frac{|B(A) \cap [1, x]|}{x}.$$
> Erdős asked in 1961 ([Er61], p. 236) whether $m_A(m) < 2\,m_A(n)$ holds for every finite $A$ and all $m > n \ge \max A$, and in 1966 / 1980 ([Er66], p. 150; [ErGr80], p. 112) whether there exists **any** absolute constant $c > 0$ such that $m_A(m) \le c\,m_A(n)$ for all $m > n \ge \max A$.

## Mathematical Summary & Attribution

1. **Mathematical solution (Thomas F. Bloom & Declan Gessel, December 2026):**
   - **Declan Gessel** discovered an explicit finite construction disproving the fixed constant $2$ (yielding ratio $\approx 2.021$).
   - **Thomas F. Bloom** ([Erdős Problem #488 exposition](https://www.erdosproblems.com/488), 13 December 2026) proved the full unboundedness theorem answering both of Erdős's questions simultaneously: **for every $X > 0$, there exist a finite nonempty set $A \subset \mathbb{N} \setminus \{0, 1\}$ and $m > n = \max A$ such that $m_A(m) > X\,m_A(n)$**. In particular, no universal constant $c \in \mathbb{R}$ bounds $m_A(m)/m_A(n)$ across intervals $m > n \ge \max A$.
2. **Lean 4 formalization (`@Drag0ndddd1118` / Qin Zhao):**
   - Formalizes both the **sharp positive bound $c = 2$ in the singleton regime $|A| = 1$** and **Bloom's full unbounded density-ratio theorem** (over both $\mathbb{Q}$ and $\mathbb{R}$), together with the direct refutation `¬ Erdos488.Erdos488Prop` of the target proposition from `FormalConjectures/ErdosProblems/488.lean`.
   - **Mertens-free elementary totient bound:** Rather than relying on analytic Mertens' theorem $\prod_{p \le y}(1 - 1/p) \asymp (\log y)^{-1}$, `JSP395/WallisTotient.lean` proves an unconditional algebraic Wallis-product bound on primorials $Q(C) = \prod_{p \le 2^C} p$:
     $$Q(C)^2 \le 4 \cdot 2^C \cdot \varphi(Q(C))^2 \qquad (\forall\, C \ge 2),$$
     yielding $\frac{2^C \varphi(Q(C))}{Q(C)} \ge 2^{C/2 - 1} \to \infty$ purely algebraically, alongside $Q(C) > 2^C$ via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`).

## Repository Architecture & Key Theorems

| File | Fully Qualified Theorem(s) | Mathematical Content |
| :--- | :--- | :--- |
| `JSP395/Statement.lean` | `Erdos488.Erdos488Prop`<br>`JSP395.multipleCount_eq_classical_card` | Exact target proposition from `FormalConjectures/ErdosProblems/488.lean` and equivalence with computable `multipleCount` / `multipleDensity`. |
| `JSP395/Singleton.lean` | `JSP395.singleton_density_lt_two`<br>`JSP395.singleton_constant_two_sharp` | Unconditional bound $m_{\{a\}}(m) < 2\,m_{\{a\}}(n)$ for all $m > n \ge a \ge 2$, and sharpness $\sup_{a, m > n \ge a} m_{\{a\}}(m)/m_{\{a\}}(n) = 2$ at $(n, m) = (2a - 1, 2a)$. |
| `JSP395/WallisTotient.lean` | `JSP395.totient_prod_primes`<br>`JSP395.primorial_sq_le_four_two_pow_totient_sq`<br>`JSP395.two_pow_lt_primorial` | Elementary Wallis-product inequality $Q(C)^2 \le 4 \cdot 2^C \varphi(Q(C))^2$ and Bertrand primorial bound $2^C < Q(C)$ for $C \ge 2$. |
| `JSP395/BloomUnbounded.lean` | `JSP395.bloom_unbounded_density_ratio`<br>`JSP395.bloom_unbounded_density_quotient`<br>`JSP395.not_erdos_488` | Polynomial smooth-number pigeonhole (`exists_doubling_index`), dyadic-lift CRT injection (`totient_mul_oddSmooth_le_multipleCount`), unboundedness $\forall X \in \mathbb{Q},\ \exists A, n < m,\ X \cdot m_A(n) < m_A(m)$, and `¬ Erdos488.Erdos488Prop`. |
| `JSP395.lean` | `JSP395.bloom_unbounded_density_ratio_real`<br>`JSP395.no_universal_interval_density_constant` | Real-valued density formulation $\forall X \in \mathbb{R},\ \exists A, n < m,\ X \cdot m_A(n) < m_A(m)$ and non-existence of any universal constant $c \in \mathbb{R}$. |
| `Proof.lean` | `jsp_000395_erdos488_disproved`<br>`jsp_000395_unbounded_real`<br>`jsp_000395_no_universal_constant`<br>`jsp_000395_singleton_lt_two` | Top-level verification entry points exporting all primary resolutions. |

## Build & Verification Instructions

### Toolchain & Dependencies

- **Lean toolchain (`lean-toolchain`):** `leanprover/lean4:v4.34.1`
- **Mathlib (`lake-manifest.json`):** commit `d13f23b723b8a846827a245b89c10fc7d3f11612`

### Reproduce Clean Build

```bash
lake exe cache get
lake build --wfail
```

### Axiom Audit

Run the standard Lean kernel axiom check:

```bash
lake env lean --stdin << 'EOF'
import Proof
#print axioms jsp_000395_erdos488_disproved
#print axioms jsp_000395_unbounded_real
#print axioms jsp_000395_no_universal_constant
#print axioms jsp_000395_singleton_lt_two
#print axioms JSP395.singleton_constant_two_sharp
#print axioms JSP395.primorial_sq_le_four_two_pow_totient_sq
#print axioms JSP395.bloom_unbounded_density_ratio
#print axioms JSP395.bloom_unbounded_density_quotient
EOF
```

Expected output (zero `sorry`, zero `admit`, zero custom axioms — only Lean's three standard foundational axioms):

```text
'jsp_000395_erdos488_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
'jsp_000395_unbounded_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'jsp_000395_no_universal_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'jsp_000395_singleton_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP395.singleton_constant_two_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP395.primorial_sq_le_four_two_pow_totient_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP395.bloom_unbounded_density_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP395.bloom_unbounded_density_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Bibliographic References

- **[Er61]** P. Erdős, *Some unsolved problems*, Magyar Tud. Akad. Mat. Kutató Int. Közl. **6** (1961), 221–254 (p. 236).
- **[Er66]** P. Erdős, *Remarks on number theory. V. Extremal problems in number theory. II*, Mat. Lapok **17** (1966), 135–155 (p. 150).
- **[ErGr80]** P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, Monographies de L'Enseignement Mathématique **28** (1980), p. 112.
- **[Gu04]** R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer (2004), Problem E5.
- **[Bl26]** T. F. Bloom, *Proof exposition for Erdős Problem #488* (generalizing a finite counterexample by D. Gessel), [https://www.erdosproblems.com/488](https://www.erdosproblems.com/488), 13 December 2026.

## License

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
