# FORM-21081: Disproof of Proposition 4.7 (Property M) and Affirmative Resolution of Question 1.5 (Equalizers of Super H-Sober Spaces)

## Executive Summary

- **Source paper:** M. Jin, H. Miao, and Q. Li, *On some open problems concerning strong d-spaces and super H-sober spaces*, `arXiv:2109.11299` (`source/main.tex`; subsequent journal version of Section 4–5 by M. Jin and Q. Li, *The answers to some questions on H-sober spaces*, Filomat 38:30, 2024).
- **Verdict:** **SOLVED_PART** (Disproof of Proposition 4.7 in `source/main.tex`, lines 606–620, which invalidates the paper's claimed resolutions of Questions 1.3–1.8; together with a complete, unconditional affirmative resolution of **Question 1.5**, `source/main.tex`, lines 104–105, originally posed by X. Xu, *Topology Appl.* 289 (2021) 107548).
- **Formalization:** Pure standalone Lean 4 (`v4.36.0`, `Init` only, zero external imports, 1332 lines) in `SuperHSoberEqualizer.lean`, verified with 0 errors, 0 warnings, and only standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 1. Source Audit and Prior-Art Check (2021–December 2026)

### 1.1 Inventory of Questions in `source/main.tex`

All ten numbered questions stated in the Introduction of `source/main.tex` (originating from Xu–Zhao 2020, Xu 2021, and Wen–Xu) are claimed to be resolved within the paper itself:

| Question | Lines in `source/main.tex` | Claimed Status in `arXiv:2109.11299` | Audit Finding |
| :--- | :--- | :--- | :--- |
| Question 1.1 (products of strong d-spaces) | 93, 205 | Negative (Section 3, Example 3.2) | Solved by explicit counterexample $L \times L$. |
| Question 1.2 (reflectivity of strong d-spaces) | 95, 207 | Negative (Section 3, Theorem 3.6) | Solved by showing $Q$ has no strong d-reflection. |
| Unnumbered question ($\mathbf{K} = \mathbf{H}\text{-}\mathbf{Sob}$) | 97, 579–580 | Positive (Section 4, lines 582–600) | Solved via $\mathrm{K}^d$. |
| Question 1.3 (products of super H-sober spaces) | 99–100 | Claimed positive via Prop. 4.7 (line 622) | **Invalidated** (Prop. 4.7 is false). |
| Question 1.4 (pointwise function spaces) | 102 | Claimed positive via Prop. 4.7 (line 622) | **Invalidated** (Prop. 4.7 is false). |
| **Question 1.5 (equalizers of super H-sober spaces)** | **104–105** | Claimed positive via Prop. 4.7 (line 622) | **Invalidated by Prop. 4.7; RESOLVED HERE affirmatively without Property M.** |
| Question 1.6 (completeness of H) | 107 | Claimed positive via Prop. 4.7 (line 622) | **Invalidated** (Prop. 4.7 is false). |
| Question 1.7 (Property M for $\mathrm{H}^d, \mathrm{H}^R, \mathrm{H}^D$) | 109 | Claimed positive via Prop. 4.7 (line 622) | **Invalidated** (Prop. 4.7 is false). |
| Question 1.8 (reflectivity of super H-sober spaces) | 111–112 | Claimed positive via Prop. 4.7 (line 622) | **Invalidated** (Prop. 4.7 is false). |
| Question 1.9 ($\mathrm{H} \mapsto \mathrm{H}^R$ closure operator) | 114 | Positive (Section 4, lines 673–702) | Proof uses Property M of $\mathrm{H}$, which is assumed in Question 1.9 itself. |
| Question 1.10 (finite product of hyper-sober spaces) | 118, 707 | Positive (Section 5, lines 727–739) | Solved directly. |

### 1.2 Literature Audit (2021–December 2026)

Literature searches across arXiv, Topology and its Applications, Filomat, and related domain-theory venues through December 2026 confirm:
- Jin and Li (*Filomat* 38:30, 2024, *The answers to some questions on H-sober spaces*) published the same claim that every irreducible subset system automatically satisfies Property M.
- No prior published paper or preprint refutes Proposition 4.7 of `arXiv:2109.11299` by constructing an irreducible subset system failing Property M.
- No prior published paper or preprint provides a Property M free proof of **Question 1.5** (that equalizers of continuous maps from a super H-sober space to a $T_0$ space are super H-sober for every irreducible subset system $\mathrm{H}$).

---

## 2. Result 1: Disproof of Proposition 4.7 (Property M Fails in General)

### 2.1 The Gap in `source/main.tex` (Lines 606–620)

Proposition 4.7 of `source/main.tex` claims that every irreducible subset system $\mathrm{H} : \mathbf{Top}_0 \to \mathbf{Set}$ satisfies Property M: for every $T_0$ space $X$, $\mathcal{K} \in \mathrm{H}(P_S(X))$, and closed $A \subseteq X$ intersecting every $K \in \mathcal{K}$, the family $\{\uparrow(K \cap A) \mid K \in \mathcal{K}\}$ belongs to $\mathrm{H}(P_S(X))$.

The proof on lines 611–613 defines $f : P_S(X) \to P_S(X)$ by $f(K) = \uparrow(K \cap A)$ for all $K \in K(X)$. However, $K(X)$ consists of **nonempty** compact saturated subsets of $X$ (line 191). Whenever $K \cap A = \emptyset$, we have $\uparrow(K \cap A) = \emptyset \notin K(X)$, so $f$ is not well-defined on $P_S(X)$.

### 2.2 Explicit Counterexample (`SuperHSober.prop_4_7_counterexample`)

Let $X = \mathbb{N} \sqcup \{b\}$ be equipped with the topology in which $U \subseteq X$ is open if and only if $U \cap \mathbb{N} = \emptyset$ or $\mathbb{N} \setminus U$ is finite.

1. $X$ is $T_1$ (hence $T_0$), so its specialization order is equality and every subset is saturated. Moreover, every subset of $X$ is compact, so $K(X) = \{K \subseteq X \mid K \neq \emptyset\}$.
2. Let $K_n = \{m \in \mathbb{N} \mid m \ge n\} \cup \{b\}$ for $n \in \mathbb{N}$, and set $\mathcal{K} = \{K_n \mid n \in \mathbb{N}\} \subseteq K(X)$. Since $K_0 \supseteq K_1 \supseteq \cdots$, $\mathcal{K}$ is a nonempty chain in $(P_S(X), \le_{P_S(X)})$ and hence irreducible in $P_S(X)$.
3. Define the minimal irreducible subset system generated by $\mathcal{K}$: for every $T_0$ space $Y$,
   $$\mathrm{H}_{\mathcal{K}}(Y) = \{\{y\} \mid y \in Y\} \cup \{g(\mathcal{K}) \mid g : P_S(X) \to Y \text{ continuous}\}.$$
   Then $H_{\mathcal{K}}$ is a valid irreducible subset system and $\mathcal{K} = \mathrm{id}(\mathcal{K}) \in H_{\mathcal{K}}(P_S(X))$.
4. The subset $A = \mathbb{N} \subseteq X$ is closed (its complement $\{b\}$ is open) and meets every $K_n \in \mathcal{K}$, with
   $$\mathcal{K}_A := \{\uparrow(K_n \cap A) \mid n \in \mathbb{N}\} = \{L_n \mid n \in \mathbb{N}\}, \qquad L_n = \{m \in \mathbb{N} \mid m \ge n\}.$$
5. Suppose for contradiction that $\mathcal{K}_A \in \mathrm{H}_{\mathcal{K}}(P_S(X))$. Since $L_0 \neq L_1$, $\mathcal{K}_A$ is not a singleton, so there exists a continuous map $g : P_S(X) \to P_S(X)$ with $g(\mathcal{K}) = \mathcal{K}_A$.
6. Since $\{b\} \in K(X)$ satisfies $\{b\} \subseteq K_n$ for all $n \in \mathbb{N}$, we have $K_n \le_{P_S(X)} \{b\}$ for all $n$. By monotonicity of continuous maps, $g(K_n) \le_{P_S(X)} g(\{b\})$, i.e., $g(\{b\}) \subseteq g(K_n)$ for all $n$. As $g(\mathcal{K}) = \mathcal{K}_A$, this forces
   $$g(\{b\}) \subseteq \bigcap_{m \in \mathbb{N}} L_m = \emptyset,$$
   contradicting $g(\{b\}) \in K(X)$.

Therefore, $\mathrm{H}_{\mathcal{K}}$ fails Property M.

---

## 3. Result 2: Unconditional Affirmative Resolution of Question 1.5

### 3.1 Theorem (`SuperHSober.question_1_5_equalizer_superHSober`)

Let $\mathrm{H} : \mathbf{Top}_0 \to \mathbf{Set}$ be an **arbitrary** irreducible subset system (not assumed to satisfy Property M), $X$ a super H-sober space, $Y$ a $T_0$ space, and $f, g : X \to Y$ continuous mappings. Then the equalizer subspace $E = E(f, g) = \{x \in X \mid f(x) = g(x)\}$ is super H-sober.

### 3.2 Proof Outline (Property M Free)

Let $i : E \hookrightarrow X$ be the subspace inclusion and let $\mathcal{M} \in \mathrm{H}(P_S(E))$.

1. Pushing forward along the continuous map $P_S(i) : P_S(E) \to P_S(X)$, $M \mapsto \uparrow_X M$, yields $P_S(i)(\mathcal{M}) \in \mathrm{H}(P_S(X))$. Since $X$ is super H-sober, there exists $K_0 \in K(X)$ such that $\overline{P_S(i)(\mathcal{M})} = \overline{\{K_0\}}$ in $P_S(X)$.
2. Because every $M \in \mathcal{M}$ is saturated in $E$ and $K_0 \subseteq \uparrow_X M$, we have $K_0 \cap E \subseteq M$ for all $M \in \mathcal{M}$.
3. **Key Claim:** For every open set $U \subseteq X$, if $K_0 \cap E \subseteq U$, then there exists $M \in \mathcal{M}$ with $M \subseteq U \cap E$.
   - Suppose otherwise, and let $F = X \setminus U$ (closed in $X$, meeting every $M \in \mathcal{M}$).
   - Every nonempty chain of closed subsets of $F$ meeting each $M \in \mathcal{M}$ has nonempty intersection with each compact set $M \subseteq X$. By Zorn's Lemma (formalized from scratch via Lewin's conforming-set argument), there exists a minimal closed set $B \subseteq F$ meeting every $M \in \mathcal{M}$.
   - Necessarily $B \cap K_0 \neq \emptyset$ (otherwise $K_0 \subseteq X \setminus B$ yields some $M \in \mathcal{M}$ disjoint from $B$). Pick $x \in B \cap K_0$.
   - Since $x \in K_0 \subseteq \uparrow_X M$ for every $M \in \mathcal{M}$, the closed set $\overline{\{x\}} \subseteq B$ meets every $M \in \mathcal{M}$; by minimality of $B$, we have $B = \overline{\{x\}}$.
   - Since $x \in (X \setminus U) \cap K_0$ and $K_0 \cap E \subseteq U$, we have $x \notin E$, i.e., $f(x) \neq g(x)$. By $T_0$ separation in $Y$, without loss of generality there exists an open $V \subseteq Y$ with $f(x) \in V$ and $g(x) \notin V$.
   - Then $B_1 = B \setminus f^{-1}(V)$ is a proper closed subset of $B$ (missing $x$), so by minimality of $B$ there exists $M_1 \in \mathcal{M}$ with $B_1 \cap M_1 = \emptyset$, hence $B \cap M_1 \subseteq f^{-1}(V)$.
   - Pick $e_1 \in B \cap M_1$. Since $e_1 \in M_1 \subseteq E$, we have $g(e_1) = f(e_1) \in V$, so $e_1 \in g^{-1}(V)$. Since $e_1 \in B = \overline{\{x\}}$ and $g^{-1}(V)$ is open, this gives $x \in g^{-1}(V)$, contradicting $g(x) \notin V$.
4. Applying the Key Claim to $U = \emptyset$ shows $K_0 \cap E \neq \emptyset$; applying it to unions of open covers shows $K_0 \cap E$ is compact in $E$ (using $K_0 \cap E \subseteq M$); saturation in $E$ is immediate. Thus $K_E := K_0 \cap E \in K(E)$, and the Key Claim together with $K_E \subseteq M$ gives $\overline{\mathcal{M}} = \overline{\{K_E\}}$ in $P_S(E)$. Hence $E$ is super H-sober.

---

## 4. Verification Summary

| Check | Deliverable | Result |
| :--- | :--- | :--- |
| Pure Lean 4 (`v4.36.0`, `Init` only) | `SuperHSoberEqualizer.lean` (1332 lines) | Exit code 0, 0 errors, 0 warnings |
| Axiom audit (`prop_4_7_counterexample`) | `#print axioms` | `[propext, Classical.choice, Quot.sound]` |
| Axiom audit (`question_1_5_equalizer_superHSober`) | `#print axioms` | `[propext, Classical.choice, Quot.sound]` |
| Hygiene + Lean + finite-model checks | `python -B verify_all.py` | Exit code 0, all checks passed |

### Remaining Open Questions (Following Disproof of Proposition 4.7)

Because Proposition 4.7 of `arXiv:2109.11299` is false, Questions 1.3, 1.4, 1.6, 1.7, and 1.8 (lines 99–112 of `source/main.tex`) remain open for general irreducible subset systems without Property M.
