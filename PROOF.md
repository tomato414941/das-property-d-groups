# Non-cyclic property-$\mathcal{D}$ finite group orders (Das Problem 7.1)

This note gives a self-contained mathematical proof resolving Problem 7.1 of Angsuman Das (`arXiv:2611.36043v1`) as formalized in Lean 4 (`v4.35.0`) in this repository. Each result is annotated with its corresponding Lean declaration in the `PropertyD` namespace.

---

## 1. Statement and context

A finite group $G$ has **property $\mathcal{D}$** (*Lean:* `PropertyD.HasPropertyD`) if any two normal subgroups of $G$ of the same cardinality are equal:
$$\forall N_1, N_2 \trianglelefteq G, \qquad |N_1| = |N_2| \implies N_1 = N_2.$$
In Lean, `PropertyD.HasPropertyD` is stated for any `[Group G]` using `Nat.card` and is quantified over `[Finite G]` in the main theorems.

A positive integer $n$ satisfies **Pazderski's condition** (*Lean:* `PropertyD.PazderskiCondition`) if there exist distinct primes $p, q \mid n$ and an integer $k$ with $1 \le k \le v_p(n)$ such that $q \mid p^k - 1$, where $v_p(n)$ denotes the $p$-adic valuation of $n$ (`n.factorization p`).

**Theorem 1 (Resolution of Das Problem 7.1)** (*Lean:* `PropertyD.problem7_1_tfae`, `PropertyD.das_problem_7_1`, `PropertyD.hasPropertyD_noncyclic_order_iff`).
*For every positive integer $n$, the following three conditions are equivalent:*
1. *There exists a finite non-cyclic group $G$ of order $n$ with property $\mathcal{D}$.*
2. *There exists a finite non-nilpotent group $G$ of order $n$.*
3. *`PropertyD.PazderskiCondition` holds for $n$: there exist distinct primes $p, q \mid n$ and an integer $1 \le k \le v_p(n)$ such that $q \mid p^k - 1$.*

Angsuman Das (*Finite groups with no two normal subgroups of the same order*, `arXiv:2611.36043v1`, 26 November 2026) defined property $\mathcal{D}$ (Definition 1.1), proved quotient inheritance (Lemma 2.1(1)), cyclicity of finite nilpotent property-$\mathcal{D}$ groups (Lemma 2.1(4)), the normal Hall subgroup extension theorem (Theorem 5.1 Case 1 and Remark 5.2), and coprime direct-product closure (Corollary 5.3). By Lemma 2.1(4), the existence of a non-nilpotent group of order $n$ is necessary for the existence of a non-cyclic property-$\mathcal{D}$ group of order $n$; Problem 7.1 asks whether this condition is sufficient. Theorem 1 answers Problem 7.1 affirmatively via $(1) \Leftrightarrow (2)$ (`PropertyD.das_problem_7_1`) and supplies the explicit arithmetic characterization $(1) \Leftrightarrow (3)$ (`PropertyD.hasPropertyD_noncyclic_order_iff`).

Marius Tărnăuceanu (*On finite groups without normal subgroups of the same order*, Memoriile Secțiilor Științifice ale Academiei Române, Ser. IV, Tome XXVIII (2005), 17–20; MR 2360443 / 2008i:20023, Zbl 1469.20021) earlier studied the same class of finite groups. Because the full text of Tărnăuceanu (2005) was not publicly accessible online during preparation of this package, novelty of the sufficiency construction in Sections 3 and 4 is stated relative to publicly indexed sources checked on 2026-11-30 and left open globally.

Gerhard Pazderski (1959) and Jonathan Pakianathan and Krishnan Shankar (2000, Theorem 1) characterized nilpotent numbers, establishing $(2) \Leftrightarrow (3)$. Standard constructions of non-nilpotent groups of order $n$ do not automatically enforce property $\mathcal{D}$. For example, at $n = 18 = 3^2 \cdot 2$, the non-nilpotent group $S_3 \times C_3$ has two distinct normal subgroups of order $3$, so it fails property $\mathcal{D}$. To obtain a uniform property-$\mathcal{D}$ witness for every $n$ satisfying Pazderski's condition, Section 4 builds the semidirect product
$$G(n) = \bigl((\mathbb{Z}/p^r\mathbb{Z} \times \mathrm{GR}(p^m, k)) \rtimes_\varphi C_{q^b}\bigr) \times C_s$$
over a finite local chain ring (Galois ring) $\mathrm{GR}(p^m, k)$.

The proof establishes the cyclic implication chain $(1) \Rightarrow (2) \Rightarrow (3) \Rightarrow (1)$:
- Section 2 develops the property-$\mathcal{D}$ toolkit in `PropertyD/Defs.lean` and proves $(1) \Rightarrow (2)$.
- Section 3 constructs the Galois ring $\mathrm{GR}(p^m, k)$ and its ideal theory in `PropertyD/GaloisRing.lean`.
- Section 4 proves $(3) \Rightarrow (1)$ constructively in `PropertyD/Construction.lean`.
- Section 5 gives a self-contained elementary proof of Pazderski's necessity direction $(2) \Rightarrow (3)$ in `PropertyD/Necessity.lean` without transfer or character theory, and assembles Theorem 1.

---

## 2. Core toolkit for property $\mathcal{D}$ and $(1) \Rightarrow (2)$

### 2.1 Closure properties and finite cyclic groups

Property $\mathcal{D}$ is invariant under group isomorphisms (*Lean:* `PropertyD.hasPropertyD_of_mulEquiv`) and passes to quotients by normal subgroups (*Lean:* `PropertyD.hasPropertyD_quotient`, Das Lemma 2.1(1)). Specifically, let $N \trianglelefteq G$ with quotient map $\pi : G \to G/N$, and let $M_1, M_2 \trianglelefteq G/N$ satisfy $|M_1| = |M_2|$. The preimages $\pi^{-1}(M_i)$ are normal in $G$ (*Lean:* `PropertyD.normal_comap`) and have cardinality $|\pi^{-1}(M_i)| = |M_i| \cdot |N|$ by Lagrange's theorem applied to $\pi|_{\pi^{-1}(M_i)} : \pi^{-1}(M_i) \twoheadrightarrow M_i$ with kernel $N$. Property $\mathcal{D}$ in $G$ forces $\pi^{-1}(M_1) = \pi^{-1}(M_2)$, hence $M_1 = M_2$ by surjectivity of $\pi$. Combining quotient and isomorphism invariance shows that property $\mathcal{D}$ passes along any surjective homomorphism of finite groups (*Lean:* `PropertyD.hasPropertyD_of_surjective`).

In a finite cyclic group $G$, for every positive integer $d$, the set $S := \{x \in G : x^d = 1\}$ has cardinality at most $d$. Every subgroup $H \le G$ of order $d$ satisfies $H \subseteq S$ by Lagrange's theorem, so $|H| = d \ge |S|$ forces $H = S$. Thus any two subgroups of $G$ with the same cardinality are equal (*Lean:* `PropertyD.subgroup_eq_of_card_eq_of_isCyclic`), and in particular every finite cyclic group has property $\mathcal{D}$ (*Lean:* `PropertyD.hasPropertyD_of_isCyclic`).

### 2.2 Cyclicity of finite nilpotent property-$\mathcal{D}$ groups

**Lemma 2.1 (Das Lemma 2.1(4))** (*Lean:* `PropertyD.isCyclic_of_isPGroup_hasPropertyD`, `PropertyD.isCyclic_of_isNilpotent_hasPropertyD`).
*Every finite nilpotent group with property $\mathcal{D}$ is cyclic. Consequently, $(1) \Rightarrow (2)$ holds in Theorem 1.*

*Proof.* First suppose $G$ is a finite $p$-group with property $\mathcal{D}$ (`PropertyD.isCyclic_of_isPGroup_hasPropertyD`). If $|G| = 1$, then $G$ is cyclic. Otherwise $\{1\} < G$, and every proper subgroup of $G$ lies inside a maximal proper subgroup (*Lean:* `PropertyD.exists_le_isCoatom_of_lt_top`, obtained by choosing a proper subgroup of maximal cardinality containing it). Because every finite $p$-group is nilpotent, every maximal subgroup $M < G$ is normal in $G$. The quotient $G/M$ is a nontrivial $p$-group, so $p \mid |G/M|$ and Cauchy's theorem gives an element $x \in G/M$ of order $p$. Pulling back $\langle x \rangle$ along $G \to G/M$ yields a subgroup strictly containing $M$, which by maximality equals $G$. Thus $G/M = \langle x \rangle$ has order $p$, and Lagrange's theorem gives $|M| \cdot p = |G|$. By property $\mathcal{D}$, any two maximal subgroups of $G$ have the same order $|G|/p$ and are therefore equal. Let $M_0$ be this unique maximal subgroup and pick $x \in G \setminus M_0$. If $\langle x \rangle < G$, then $\langle x \rangle \le M$ for some maximal subgroup $M$; uniqueness gives $M = M_0$, contradicting $x \notin M_0$. Hence $G = \langle x \rangle$ is cyclic.

Now let $G$ be any finite nilpotent group with property $\mathcal{D}$ (`PropertyD.isCyclic_of_isNilpotent_hasPropertyD`). Then $G$ is isomorphic to the direct product $\prod_{p \mid |G|} P_p$ of its unique Sylow $p$-subgroups. Each factor $P_p$ is a surjective image of $G$, so $P_p$ inherits property $\mathcal{D}$ (`PropertyD.hasPropertyD_of_surjective`) and is cyclic by the $p$-group case. Because the orders $|P_p|$ are pairwise coprime, the direct product $\prod_{p \mid |G|} P_p$ is cyclic (*Lean:* `PropertyD.isCyclic_pi_of_pairwise_coprime`, proved by induction on the finite index set), and therefore $G$ is cyclic. $\square$

The same argument applied to the abelian group $Z(G)$, whose subgroups are all normal in $G$, shows that the center of any finite property-$\mathcal{D}$ group is cyclic (*Lean:* `PropertyD.isCyclic_center_of_hasPropertyD`, the center part of Das Lemma 2.1(3)).

### 2.3 Normal Hall extensions and coprime direct products

**Proposition 2.2 (Normal Hall extension theorem; Das Theorem 5.1 Case 1 / Remark 5.2)** (*Lean:* `PropertyD.hasPropertyD_of_normal_hall`).
*Let $G$ be a finite group and let $N \trianglelefteq G$ be a normal Hall subgroup, meaning $\gcd(|N|, |G/N|) = 1$. Suppose that $G/N$ has property $\mathcal{D}$, and that any two normal subgroups $L_1, L_2 \trianglelefteq G$ satisfying $L_1, L_2 \le N$ and $|L_1| = |L_2|$ are equal. Then $G$ has property $\mathcal{D}$.*

*Proof.* Let $\pi : G \to G/N$ be the quotient map and let $K_1, K_2 \trianglelefteq G$ satisfy $|K_1| = |K_2|$. For each $K \le G$, restricting $\pi$ to $K \twoheadrightarrow \pi(K)$ has kernel $K \cap N$, so
$$|K| = |K \cap N| \cdot |\pi(K)|,$$
with $|K \cap N| \mid |N|$ and $|\pi(K)| \mid |G/N|$. Since $\gcd(|N|, |G/N|) = 1$, comparing $|K_1 \cap N| \cdot |\pi(K_1)| = |K_2 \cap N| \cdot |\pi(K_2)|$ forces $|K_1 \cap N| = |K_2 \cap N|$ and $|\pi(K_1)| = |\pi(K_2)|$. Because $K_i \cap N \trianglelefteq G$ lie in $N$ and $\pi(K_i) \trianglelefteq G/N$ (*Lean:* `PropertyD.normal_map_of_surjective`), the hypotheses yield
$$K_1 \cap N = K_2 \cap N \qquad \text{and} \qquad \pi(K_1) = \pi(K_2).$$

To prove $K_1 \le K_2$, let $x \in K_1$ and set $k := |\pi(K_1)|$ and $m := |N|$. First, $\pi(x^k) = \pi(x)^k = 1$, so $x^k \in K_1 \cap N = K_2 \cap N \le K_2$. Second, since $\pi(x) \in \pi(K_1) = \pi(K_2)$, there exists $b \in K_2$ with $\pi(b) = \pi(x)$, giving $b^{-1} x \in N$ and hence $(b^{-1} x)^m = 1$. Under the quotient map $\pi_{K_2} : G \to G/K_2$, we have $\pi_{K_2}(x) = \pi_{K_2}(b \cdot b^{-1} x) = \pi_{K_2}(b^{-1} x)$, so $\pi_{K_2}(x^m) = \pi_{K_2}((b^{-1} x)^m) = 1$, meaning $x^m \in K_2$. Because $k \mid |G/N|$, we have $\gcd(k, m) = 1$. Writing $1 = k a + m b$ for $a, b \in \mathbb{Z}$ via Bézout's identity yields $x = (x^k)^a (x^m)^b \in K_2$. By symmetry, $K_2 \le K_1$, so $K_1 = K_2$. $\square$

**Corollary 2.3 (Coprime direct products; Das Corollary 5.3)** (*Lean:* `PropertyD.hasPropertyD_prod_of_coprime`).
*If $G$ and $H$ are finite groups with $\gcd(|G|, |H|) = 1$ and both have property $\mathcal{D}$, then $G \times H$ has property $\mathcal{D}$.*

*Proof.* Apply Proposition 2.2 to the normal Hall subgroup $N := \{1\} \times H \trianglelefteq G \times H$, noting that $(G \times H)/N \cong G$, $N \cong H$, and any normal subgroup of $G \times H$ contained in $N$ pulls back to a normal subgroup of $N$ of the same order. $\square$

---

## 3. Galois ring engine

Throughout this section, fix distinct primes $p \neq q$ and an integer $m \ge 1$. Let $k := \mathrm{ord}_q(p)$ be the multiplicative order of $p$ in $(\mathbb{Z}/q\mathbb{Z})^\times$, so $k > 0$ (*Lean:* `PropertyD.orderOf_prime_zmod_pos`) and $q \mid p^k - 1$ (*Lean:* `PropertyD.dvd_pow_orderOf_sub_one`). Define the $q$-th prime cyclotomic polynomial over $\mathbb{Z}$ (*Lean:* `PropertyD.cyclotomicPrime`):
$$\Phi_q(X) := \sum_{t = 0}^{q - 1} X^t \in \mathbb{Z}[X].$$
It satisfies $\Phi_q(X)(X - 1) = X^q - 1$, is monic, and has degree $q - 1$ (*Lean:* `PropertyD.cyclotomicPrime_mul_X_sub_one`, `PropertyD.cyclotomicPrime_monic`, `PropertyD.cyclotomicPrime_natDegree`).

### 3.1 Factoring $\Phi_q$ modulo $p$ and elementary Hensel lifting

**Lemma 3.1 (Irreducible factor of $\Phi_q$ over $\mathbb{F}_p$)** (*Lean:* `PropertyD.exists_irred_factor_cyclotomicPrime`).
*In $\mathbb{F}_p[X]$, the reduction $\overline{\Phi}_q(X)$ has a monic irreducible factor $\bar{f}$ of exact degree $k = \mathrm{ord}_q(p)$ that is coprime to its cofactor $\bar{g}$ (so $\overline{\Phi}_q = \bar{f} \bar{g}$ and $\gcd(\bar{f}, \bar{g}) = 1$).*

*Proof.* Since $\deg \overline{\Phi}_q = q - 1 \ge 1$, $\overline{\Phi}_q$ is a nonzero non-unit in $\mathbb{F}_p[X]$, so it has an irreducible factor. Rescaling by the inverse of its leading coefficient yields a monic irreducible factor $\bar{f}$ with $\overline{\Phi}_q = \bar{f} \bar{g}$.

For coprimality, suppose $\bar{f} \mid \bar{g}$. Then $\bar{f}^2 \mid \overline{\Phi}_q(X)(X - 1) = X^q - 1$ in $\mathbb{F}_p[X]$. Taking formal derivatives gives $\bar{f} \mid q X^{q - 1}$. Because $p \neq q$, the element $q$ is nonzero (hence invertible) in $\mathbb{F}_p$, so $\bar{f} \mid X^{q - 1}$. Irreducibility of $\bar{f}$ forces $\bar{f} \mid X$, and irreducibility of $X$ makes $\bar{f}$ associate to $X$. Hence $X \mid X^q - 1$, contradicting evaluation at $0$ ($-1 \neq 0$).

To determine $\deg \bar{f}$, let $F := \mathbb{F}_p[X]/(\bar{f})$ and $\bar{\alpha} := \bar{X} \in F$. The power basis gives $|F| = p^{\deg \bar{f}}$. Since $\overline{\Phi}_q(\bar{\alpha}) = 0$, we have $\bar{\alpha}^q = 1$. Moreover $\bar{\alpha} \neq 1$, because $\overline{\Phi}_q(1) = q \neq 0$ in $F$ (as $p \neq q$). Thus $\bar{\alpha} \in F^\times$ has exact prime order $q$, so $q \mid |F^\times| = p^{\deg \bar{f}} - 1$. Hence $p^{\deg \bar{f}} \equiv 1 \pmod q$, so $k = \mathrm{ord}_q(p) \mid \deg \bar{f}$, giving $k \le \deg \bar{f}$ since $\deg \bar{f} > 0$. Conversely, $q \mid p^k - 1$ implies $\bar{\alpha}^{p^k} = \bar{\alpha}$. Because $\mathrm{char}(F) = p$ and $c^{p^k} = c$ for every $c \in \mathbb{F}_p$, the Frobenius iterate $x \mapsto x^{p^k}$ fixes every polynomial in $\bar{\alpha}$, hence fixes all of $F$. Every element of $F$ is therefore a root of $X^{p^k} - X \in F[X]$, so $p^{\deg \bar{f}} = |F| \le p^k$ and $\deg \bar{f} \le k$. Thus $\deg \bar{f} = k$. $\square$

**Lemma 3.2 (Elementary Hensel lifting in $\mathbb{Z}[X]$)** (*Lean:* `PropertyD.hensel_lift_int`).
*Let $H \in \mathbb{Z}[X]$ reduce modulo $p$ to $\bar{f} \bar{g}$ in $\mathbb{F}_p[X]$, where $\bar{f}$ is monic and $\bar{f}, \bar{g}$ are coprime in $\mathbb{F}_p[X]$. Then for every $t \ge 1$, there exist $f, g, h \in \mathbb{Z}[X]$ such that $f$ is monic, $\deg f = \deg \bar{f}$, $f \equiv \bar{f} \pmod p$, $g \equiv \bar{g} \pmod p$, and $H - fg = p^t h$.*

*Proof.* Choose $\bar{a}, \bar{b} \in \mathbb{F}_p[X]$ with $\bar{a}\bar{f} + \bar{b}\bar{g} = 1$, and lift them coefficientwise to $a, b \in \mathbb{Z}[X]$ (*Lean:* `PropertyD.liftPolyZMod`, `PropertyD.liftPolyZMod_map`). We induct on $t \ge 1$.

For $t = 1$, lift $\bar{f}$ to a monic polynomial $f_1 \in \mathbb{Z}[X]$ of degree $\deg \bar{f}$ (*Lean:* `PropertyD.liftMonicZMod`, `PropertyD.liftMonicZMod_monic`, `PropertyD.liftMonicZMod_natDegree`, `PropertyD.liftMonicZMod_map`) and lift $\bar{g}$ to $g_1$. Then $H - f_1 g_1$ reduces to $0$ modulo $p$, so $H - f_1 g_1 = p h_1$ for some $h_1 \in \mathbb{Z}[X]$ (*Lean:* `PropertyD.exists_eq_C_mul_of_map_zmod_eq_zero`).

For the inductive step from $n \ge 1$ to $n + 1$, suppose $H - fg = p^n h$ with $f$ monic of degree $\deg \bar{f}$, $f \equiv \bar{f} \pmod p$, and $g \equiv \bar{g} \pmod p$. Divide $bh$ by the monic polynomial $f$ in $\mathbb{Z}[X]$ to write $bh = f q_0 + u$ with $\deg u < \deg f$ (using $\deg 0 = -\infty$ if $\deg f = 0$). Set
$$v := ah + q_0 g, \qquad f' := f + p^n u, \qquad g' := g + p^n v.$$
Because $\deg(p^n u) \le \deg u < \deg f$, $f'$ stays monic of degree $\deg \bar{f}$, and $f' \equiv \bar{f} \pmod p$, $g' \equiv \bar{g} \pmod p$. Furthermore,
$$fv + gu = f(ah + q_0 g) + g(bh - f q_0) = (af + bg)h,$$
so $h - fv - gu = (1 - (af + bg))h \equiv 0 \pmod p$, giving $h - fv - gu = p r$ for some $r \in \mathbb{Z}[X]$. Expanding $H - f' g'$ yields
$$H - f' g' = (H - fg) - p^n(fv + gu) - p^{2n} uv = p^n(h - fv - gu) - p^{2n} uv = p^{n+1}\bigl(r - p^{n-1} uv\bigr). \quad \square$$

### 3.2 Structure of the Galois ring $\mathrm{GR}(p^m, k)$

Applying Lemma 3.1 and Lemma 3.2 to $H = \Phi_q$ at $t = m$ and reducing modulo $p^m$ produces a monic polynomial $f \in (\mathbb{Z}/p^m\mathbb{Z})[X]$ of degree $k = \mathrm{ord}_q(p)$ that reduces modulo $p$ to $\bar{f}$ and divides $\Phi_q$ in $(\mathbb{Z}/p^m\mathbb{Z})[X]$ (*Lean:* `PropertyD.GaloisRingData`, `PropertyD.exists_galoisRingData`). Define the Galois ring and its distinguished root (*Lean:* `PropertyD.GaloisRing`, `PropertyD.galoisRoot`):
$$R := \mathrm{GR}(p^m, k) := (\mathbb{Z}/p^m\mathbb{Z})[X]/(f), \qquad \alpha := \bar{X} \in R.$$

**Theorem 3.3 (Structure of $R = \mathrm{GR}(p^m, k)$).**
*The commutative ring $R$ and element $\alpha \in R$ have the following properties:*
1. *$p^m = 0$ in $R$ (`PropertyD.galoisRing_p_pow_eq_zero`), and $|R| = p^{mk}$ (`PropertyD.galoisRing_card`).*
2. *$\sum_{t=0}^{q-1} \alpha^t = 0$ (`PropertyD.galoisRoot_sum_eq_zero`), $\alpha^q = 1$ (`PropertyD.galoisRoot_pow_eq_one`), and $\alpha \neq 1$ (`PropertyD.galoisRoot_ne_one`).*
3. *Reduction modulo $p$ induces a surjective ring homomorphism $\rho : R \twoheadrightarrow F := \mathbb{F}_p[X]/(\bar{f})$ sending $\alpha \mapsto \bar{\alpha}$ (`PropertyD.galoisModP`, `PropertyD.galoisModP_root`, `PropertyD.galoisModP_of`, `PropertyD.galoisModP_surjective`) with $\ker \rho = (p)$ (`PropertyD.galoisModP_eq_zero_iff`). Every $u \in R \setminus (p)$ is a unit in $R$ (`PropertyD.galoisRing_isUnit_of_not_mem_span_p`).*
4. *Every nonzero element $x \in R$ has the form $x = p^s u$ for some $0 \le s < m$ and unit $u \in R^\times$ (`PropertyD.galoisRing_exists_p_pow_mul_unit`). Consequently, every ideal $I$ of $R$ equals $(p^s)$ for some $0 \le s \le m$ (`PropertyD.galoisRing_ideal_eq_span_p_pow`), and $|(p^s)| = p^{(m - s)k}$ (`PropertyD.galoisRing_card_span_p_pow`).*
5. *Every additive subgroup $U \le (R, +)$ closed under multiplication by $\alpha$ is an ideal of $R$ (`PropertyD.galoisRing_addSubgroup_is_ideal`).*

*Proof.*
1. The image of $p^m$ vanishes in $\mathbb{Z}/p^m\mathbb{Z}$, hence in $R$. Since $f$ is monic of degree $k$, the power basis $1, \alpha, \dots, \alpha^{k-1}$ identifies $R$ bijectively with $(\mathbb{Z}/p^m\mathbb{Z})^k$, giving $|R| = (p^m)^k = p^{mk}$.
2. Because $f \mid \Phi_q$ in $(\mathbb{Z}/p^m\mathbb{Z})[X]$, evaluating at $\alpha$ gives $\sum_{t=0}^{q-1} \alpha^t = 0$. Multiplying by $\alpha - 1$ gives $\alpha^q - 1 = 0$, so $\alpha^q = 1$. If $\alpha = 1$, then $q = \sum_{t=0}^{q-1} 1 = 0$ in $R$, and reducing modulo $p$ via $\rho$ (constructed in part 3) gives $q = 0$ in $F$, contradicting $p \neq q$.
3. Because $f \equiv \bar{f} \pmod p$, the universal property of $R = (\mathbb{Z}/p^m\mathbb{Z})[X]/(f)$ yields a ring homomorphism $\rho : R \to F$ lifting reduction modulo $p$ and sending $\alpha \mapsto \bar{\alpha}$. Any element of $F$ is represented by a polynomial $P \in \mathbb{F}_p[X]$, which lifts to $\mathbb{Z}[X]$ and reduces to $(\mathbb{Z}/p^m\mathbb{Z})[X]$, proving surjectivity. Expressing $x \in R$ in the power basis $x = \sum_{i=0}^{k-1} c_i \alpha^i$ ($c_i \in \mathbb{Z}/p^m\mathbb{Z}$), linear independence of $1, \bar{\alpha}, \dots, \bar{\alpha}^{k-1}$ over $\mathbb{F}_p$ shows $\rho(x) = 0$ if and only if each $c_i \equiv 0 \pmod p$, which holds if and only if $x \in (p)$. Now let $u \in R \setminus (p)$. Since $F$ is a field and $\rho(u) \neq 0$, surjectivity gives $v \in R$ with $\rho(v) = \rho(u)^{-1}$. Setting $y := 1 - uv$, we have $\rho(y) = 0$, so $y \in (p)$ and therefore $y^m = 0$ by part 1. Hence
   $$u \cdot \Bigl(v \sum_{j = 0}^{m - 1} y^j\Bigr) = (1 - y) \sum_{j = 0}^{m - 1} y^j = 1 - y^m = 1,$$
   so $u \in R^\times$.
4. Given $x \in R \setminus \{0\}$, let $s \in \{0, \dots, m\}$ be maximal with $x \in (p^s)$. Since $p^m = 0$ and $x \neq 0$, we have $s < m$. Writing $x = p^s u$, maximality of $s$ implies $u \notin (p)$, so $u \in R^\times$ by part 3. Now let $I \trianglelefteq R$ be any ideal. If $I = (0)$, then $I = (p^m)$. Otherwise let $s < m$ be minimal such that $p^s u \in I$ for some $u \in R^\times$. Then $p^s = (p^s u) u^{-1} \in I$, so $(p^s) \subseteq I$. Conversely, any nonzero $x \in I$ has the form $p^t v$ with $v \in R^\times$ and $t \ge s$ by minimality of $s$, so $x = p^s(p^{t-s} v) \in (p^s)$. Thus $I = (p^s)$. Finally, for $0 \le s \le m$, the map $(\mathbb{Z}/p^{m-s}\mathbb{Z})^k \to (p^s)$ sending $(c_0, \dots, c_{k-1}) \mapsto p^s \sum_{i=0}^{k-1} \tilde{c}_i \alpha^i$ (where $\tilde{c}_i \in \{0, \dots, p^{m-s} - 1\}$ is the canonical representative of $c_i$) is bijective: injectivity follows because $p^s \tilde{c}_i < p^m$ for each coordinate in the power basis, and surjectivity follows by replacing each coordinate of $y$ in $p^s y$ with its remainder modulo $p^{m-s}$ (since $p^s \cdot p^{m-s} = p^m = 0$). Hence $|(p^s)| = (p^{m-s})^k = p^{(m-s)k}$.
5. Suppose $U \le (R, +)$ satisfies $\alpha U \subseteq U$. By induction, $\alpha^n U \subseteq U$ for all $n \ge 0$. For any scalar $c \in \mathbb{Z}/p^m\mathbb{Z}$ with canonical representative $\tilde{c} \in \{0, \dots, p^m - 1\}$, multiplying by $c$ in $R$ equals repeated addition $\tilde{c} \cdot x$, so $c \alpha^n x \in U$ for every $x \in U$. Since every element of $R$ is a finite sum of monomials $c \alpha^n$, $U$ is closed under multiplication by all of $R$, so $U$ is an ideal of $R$. $\square$

---

## 4. Constructive sufficiency $(3) \Rightarrow (1)$

**Theorem 4.1 (Core $p^a q^b$ semidirect product)** (*Lean:* `PropertyD.exists_nonabelian_propertyD_prime_power_pair`).
*Let $p \neq q$ be distinct primes, let $b \ge 1$, and let $a \ge k := \mathrm{ord}_q(p)$. Write $a = mk + r$ with $m := \lfloor a/k \rfloor \ge 1$ and $0 \le r < k$. Then the semidirect product*
$$H := \bigl(\mathbb{Z}/p^r\mathbb{Z} \times \mathrm{GR}(p^m, k)\bigr) \rtimes_\varphi C_{q^b}$$
*is a finite non-abelian (hence non-cyclic) group of order $p^a q^b$ with property $\mathcal{D}$.*

*Proof.* Let $R := \mathrm{GR}(p^m, k)$ and $\alpha \in R$ be given by Theorem 3.3 (`PropertyD.exists_galoisRingData`). Write $P := \mathbb{Z}/p^r\mathbb{Z} \times R$ as a multiplicative group and $Q := C_{q^b}$ (realized as `Multiplicative (ZMod (q ^ b))`, which is cyclic of order $q^b$ by `PropertyD.isCyclic_multiplicative_zmod` and `PropertyD.nat_card_multiplicative_zmod`). Then $|P| = p^r \cdot p^{mk} = p^a$ and $|Q| = q^b$.

Define $\psi \in \mathrm{Aut}(P)$ by $\psi(u, v) := (u, \alpha v)$, with inverse $\psi^{-1}(u, v) = (u, \alpha^{q-1} v)$ since $\alpha^q = 1$. By induction, $\psi^t(u, v) = (u, \alpha^t v)$ for all $t \ge 0$, so $\psi^q = \mathrm{id}_P$. Because $q \mid q^b$, the map $\varphi : Q \to \mathrm{Aut}(P)$ sending $t \bmod q^b \mapsto \psi^t$ is a well-defined group homomorphism. Set $H := P \rtimes_\varphi Q$; then $|H| = |P| \cdot |Q| = p^a q^b$.

To show that $H$ is non-cyclic, let $g_1$ be the generator $1 \bmod q^b$ of $Q$ (since $q^b > 1$, its canonical representative is $1$) and let $n_1 := (0, 1) \in P$. In $H$, conjugation gives
$$g_1 n_1 g_1^{-1} = \varphi(g_1)(n_1) = \psi(0, 1) = (0, \alpha) \neq (0, 1) = n_1$$
because $\alpha \neq 1$. Thus $H$ is non-abelian, hence non-cyclic.

To prove `PropertyD.HasPropertyD` for $H$, let $N := P \times \{1\} \trianglelefteq H$. Then $|N| = p^a$ and $H/N \cong Q = C_{q^b}$ has order $q^b$, so $\gcd(|N|, |H/N|) = 1$. Since $H/N \cong C_{q^b}$ is cyclic, it has property $\mathcal{D}$ (`PropertyD.hasPropertyD_of_isCyclic`). By Proposition 2.2 (`PropertyD.hasPropertyD_of_normal_hall`), it suffices to show that any two normal subgroups $L_1, L_2 \trianglelefteq H$ contained in $N$ with $|L_1| = |L_2|$ are equal.

Let $L \trianglelefteq H$ satisfy $L \le N$, and let $U \le (\mathbb{Z}/p^r\mathbb{Z} \times R, +)$ be the corresponding additive subgroup. Normality of $L$ in $H$ means $L$ is invariant under conjugation by $g_1$, so $(u, v) \in U \implies (u, \alpha v) \in U$, and by induction $(u, \alpha^t v) \in U$ for every $t \ge 0$. Because $\gcd(q, p^a) = 1$, there exists $c \in \mathbb{N}$ with $c q \equiv 1 \pmod{p^a}$; since $r \le a$, we also have $c q \equiv 1 \pmod{p^r}$. For every $(u, v) \in U$, summing over the order-$q$ orbit gives
$$\sum_{t = 0}^{q - 1} (u, \alpha^t v) = \Bigl(q u,\; \Bigl(\sum_{t = 0}^{q - 1} \alpha^t\Bigr) v\Bigr) = (qu, 0) \in U,$$
using $\sum_{t=0}^{q-1} \alpha^t = 0$ from Theorem 3.3(2). Scaling by $c$ yields $(u, 0) = c(qu, 0) \in U$, and subtracting yields $(0, v) = (u, v) - (u, 0) \in U$. Thus $U$ splits as a direct product $U = U_A \times U_R$, where
$$U_A := \{u \in \mathbb{Z}/p^r\mathbb{Z} : (u, 0) \in U\} \le \mathbb{Z}/p^r\mathbb{Z}, \qquad U_R := \{v \in R : (0, v) \in U\} \le (R, +).$$
Because $U_R$ is closed under multiplication by $\alpha$, Theorem 3.3(5) and Theorem 3.3(4) (`PropertyD.galoisRing_addSubgroup_is_ideal`, `PropertyD.galoisRing_ideal_eq_span_p_pow`, `PropertyD.galoisRing_card_span_p_pow`) show that $U_R = (p^e)$ for some $0 \le e \le m$, of cardinality $|U_R| = p^{(m - e)k}$. Meanwhile $|U_A|$ divides $|\mathbb{Z}/p^r\mathbb{Z}| = p^r$, so $|U_A| = p^j$ for some $0 \le j \le r < k$. Hence
$$|L| = |U_A| \cdot |U_R| = p^{(m - e)k + j}, \qquad 0 \le e \le m,\quad 0 \le j \le r < k.$$

Now suppose $L_1, L_2 \trianglelefteq H$ lie in $N$ with $|L_1| = |L_2|$, corresponding to $(U_{A,1}, e_1, j_1)$ and $(U_{A,2}, e_2, j_2)$. Equating exponents of $p$ gives
$$(m - e_1)k + j_1 = (m - e_2)k + j_2.$$
Because $0 \le j_1, j_2 < k$, uniqueness of Euclidean division by $k$ forces $m - e_1 = m - e_2$ (hence $e_1 = e_2$) and $j_1 = j_2$. Since $\mathbb{Z}/p^r\mathbb{Z}$ is cyclic, $|U_{A,1}| = p^{j_1} = p^{j_2} = |U_{A,2}|$ forces $U_{A,1} = U_{A,2}$ (`PropertyD.subgroup_eq_of_card_eq_of_isCyclic`). Therefore $L_1 = L_2$, and $H$ has property $\mathcal{D}$. $\square$

**Theorem 4.2 (Full sufficiency $(3) \Rightarrow (1)$)** (*Lean:* `PropertyD.exists_noncyclic_hasPropertyD_of_pazderski`).
*For every positive integer $n$ satisfying `PropertyD.PazderskiCondition`, there exists a finite non-cyclic group $G(n)$ of order $n$ with property $\mathcal{D}$.*

*Proof.* Let $p, q \mid n$ be distinct primes and $1 \le k_0 \le v_p(n)$ satisfy $q \mid p^{k_0} - 1$. Set $a := v_p(n)$, $b := v_q(n) \ge 1$, and $k := \mathrm{ord}_q(p)$. Since $p^{k_0} \equiv 1 \pmod q$, we have $k \mid k_0$, hence $k \le k_0 \le a$. Write $n = p^a q^b s$ with $s := n / (p^a q^b) \ge 1$; by definition of $v_p(n)$ and $v_q(n)$, $\gcd(p^a q^b, s) = 1$. Let $H$ be the non-cyclic property-$\mathcal{D}$ group of order $p^a q^b$ from Theorem 4.1, and set
$$G(n) := H \times C_s = \bigl((\mathbb{Z}/p^r\mathbb{Z} \times \mathrm{GR}(p^m, k)) \rtimes_\varphi C_{q^b}\bigr) \times C_s.$$
Then $|G(n)| = p^a q^b s = n$. Since $C_s$ is cyclic it has property $\mathcal{D}$ (`PropertyD.hasPropertyD_of_isCyclic`), and Corollary 2.3 (`PropertyD.hasPropertyD_prod_of_coprime`) yields property $\mathcal{D}$ for $G(n)$. Finally, the first projection $G(n) \twoheadrightarrow H$ shows that $G(n)$ is non-cyclic because $H$ is non-cyclic. $\square$

*Concrete illustrations.* For $n = 18 = 3^2 \cdot 2$ ($p = 3, q = 2, k = 1, m = 2, r = 0, b = 1, s = 1$), $\mathrm{GR}(3^2, 1) = \mathbb{Z}/9\mathbb{Z}$ with $\alpha = -1$, giving $G(18) = C_9 \rtimes C_2 \cong D_{18}$. For $n = 24 = 2^3 \cdot 3$ ($p = 2, q = 3, k = 2, m = 1, r = 1, b = 1, s = 1$), $\mathrm{GR}(2, 2) = \mathbb{F}_4$, giving $G(24) = (\mathbb{Z}/2\mathbb{Z} \times \mathbb{F}_4) \rtimes C_3 \cong C_2 \times A_4$, whose normal subgroups inside the Sylow $2$-subgroup have pairwise distinct orders $1, 2, 4, 8$.

---

## 5. Elementary proof of Pazderski's necessity criterion $(2) \Rightarrow (3)$

The negation of `PropertyD.PazderskiCondition` passes to every positive divisor: if $n \ge 1$ fails Pazderski's condition and $d \mid n$ with $d \ge 1$, then $v_p(d) \le v_p(n)$ for every prime $p$, so $d$ also fails Pazderski's condition (*Lean:* `PropertyD.not_pazderski_of_dvd`).

### 5.1 Prime-order automorphisms and centralizer quotients

**Lemma 5.1 (Fixed-point prime-order automorphism lemma)** (*Lean:* `PropertyD.prime_dvd_pow_sub_one_of_aut_pGroup`).
*Let $P$ be a finite $p$-group of order $p^a$, and let $\sigma \in \mathrm{Aut}(P)$ satisfy $\sigma^q = 1$ and $\sigma \neq 1$ for a prime $q \neq p$. Then there exists $1 \le k \le a$ such that $q \mid p^k - 1$.*

*Proof.* Let $Q := C_q$ (realized as $\mathbb{Z}/q\mathbb{Z}$ written multiplicatively) act on $P$ by $(t \bmod q) \cdot x := \sigma^t(x)$, which is well-defined because $\sigma^q = 1$. The fixed-point set $\mathrm{Fix}_Q(P)$ equals the subgroup $P_0 := \{x \in P : \sigma(x) = x\} \le P$. Thus $|P_0| = p^c$ for some $c \le a$; because $\sigma \neq 1$, $P_0 < P$, so $c < a$. Since $Q$ is a $q$-group acting on the finite set $P$, the orbit-stabilizer congruence (`IsPGroup.card_modEq_card_fixedPoints`) gives
$$p^a = |P| \equiv |\mathrm{Fix}_Q(P)| = p^c \pmod q.$$
Therefore $q \mid p^a - p^c = p^c(p^{a - c} - 1)$. Because $\gcd(q, p^c) = 1$, we obtain $q \mid p^{a - c} - 1$, so $k := a - c$ satisfies $1 \le k \le a$ and $q \mid p^k - 1$. $\square$

**Lemma 5.2 (Centralizer quotient of a normal $p$-subgroup)** (*Lean:* `PropertyD.normal_centralizer_of_normal`, `PropertyD.isPGroup_quotient_centralizer_of_not_pazderski`).
*Let $G$ be a finite group whose order $|G|$ fails `PropertyD.PazderskiCondition`, and let $P \trianglelefteq G$ be a normal $p$-subgroup. Then $C_G(P) \trianglelefteq G$ and $G / C_G(P)$ is a $p$-group.*

*Proof.* Normality of $P$ implies $C_G(P) \trianglelefteq G$ (`PropertyD.normal_centralizer_of_normal`). Suppose for contradiction that some prime $q \neq p$ divides $|G / C_G(P)|$. By Cauchy's theorem, there exists $g \in G$ whose image in $G / C_G(P)$ has order $q$, meaning $g \notin C_G(P)$ and $g^q \in C_G(P)$. Conjugation by $g$ defines an automorphism $\sigma \in \mathrm{Aut}(P)$ satisfying $\sigma^q = 1$ and $\sigma \neq 1$. Writing $|P| = p^a$, Lemma 5.1 yields $1 \le k \le a$ with $q \mid p^k - 1$. Since $p^a = |P| \mid |G|$ gives $p \mid |G|$ and $a \le v_p(|G|)$, while $q \mid |G / C_G(P)| \mid |G|$, the triple $(p, q, k)$ satisfies `PropertyD.PazderskiCondition` for $|G|$, a contradiction. Hence $p$ is the only possible prime divisor of $|G / C_G(P)|$, so $G / C_G(P)$ is a $p$-group. $\square$

### 5.2 Impossibility of simple minimal non-nilpotent groups

**Lemma 5.3 (Schmidt–Iwasawa counting argument)** (*Lean:* `PropertyD.not_isSimple_of_proper_subgroups_nilpotent`).
*No finite non-nilpotent group $G$ can simultaneously have every proper subgroup nilpotent and no nontrivial proper normal subgroups.*

*Proof.* Suppose for contradiction that such a finite group $G$ exists. Then $G$ is nontrivial and non-cyclic (every cyclic group is abelian, hence nilpotent).

First, let $M < G$ be any maximal proper subgroup (`IsCoatom M`). If $M = \{1\}$, choosing $x \in G \setminus \{1\}$ gives $M < \langle x \rangle$, so $\langle x \rangle = G$ by maximality, contradicting non-cyclicity. Hence $|M| \ge 2$. Since $M \le N_G(M)$ and $G$ has no nontrivial proper normal subgroup, $N_G(M) = G$ would force $M \trianglelefteq G$, impossible; maximality therefore gives $N_G(M) = M$. Because $M \neq G$, we also have $[G : M] \ge 2$.

*Step 1: Distinct maximal subgroups intersect trivially.* Let $(A, B)$ be a pair of distinct maximal subgroups of $G$ maximizing $|A \cap B|$, and set $D := A \cap B$. Suppose $D \neq \{1\}$. Because $D \le A < G$ and $G$ has no nontrivial proper normal subgroup, $N_G(D) < G$, so $N_G(D) \le C$ for some maximal subgroup $C$ (`PropertyD.exists_le_isCoatom_of_lt_top`). Let $X$ be any maximal subgroup with $D < X$. By hypothesis $X$ is nilpotent and therefore satisfies the normalizer condition: $D < N_X(D) \le X \cap N_G(D) \le X \cap C$. Thus $|D| < |X \cap C|$; by maximality of $|A \cap B|$ among distinct pairs, we must have $X = C$. Since $A$ and $B$ are distinct maximal subgroups, neither contains the other, so $D < A$ and $D < B$, forcing $A = C = B$, a contradiction. Therefore $D = \{1\}$, and every pair of distinct maximal subgroups intersects trivially.

*Step 2: Conjugacy-class element count.* For any maximal subgroup $M$, set
$$S(M) := \bigcup_{g \in G} \bigl(g M g^{-1} \setminus \{1\}\bigr).$$
Because $N_G(M) = M$, distinct left cosets $g_1 M \neq g_2 M$ give distinct maximal conjugates $g_1 M g_1^{-1} \neq g_2 M g_2^{-1}$, which meet trivially by Step 1. Consequently, the map $(G/M) \times (M \setminus \{1\}) \to G$ sending $(gM, m) \mapsto g m g^{-1}$ is injective with image $S(M)$, yielding
$$|S(M)| = [G : M](|M| - 1) = |G| - [G : M].$$

*Step 3: Counting contradiction.* Choose a maximal subgroup $M$ of $G$ (`PropertyD.exists_le_isCoatom_of_lt_top` applied to $\{1\} < G$). Because $[G : M] \ge 2$, we have $|S(M)| = |G| - [G : M] < |G| - 1 = |G \setminus \{1\}|$, so there exists $x \in G \setminus \{1\}$ outside $S(M)$. Since $G$ is non-cyclic, $\langle x \rangle < G$, so $\langle x \rangle \le M'$ for some maximal subgroup $M'$. Then $M'$ is not conjugate to $M$ (else $x \in S(M)$), so every conjugate of $M$ is distinct from every conjugate of $M'$, and Step 1 forces $S(M) \cap S(M') = \emptyset$. Since $S(M) \cup S(M') \subseteq G \setminus \{1\}$,
$$(|G| - [G : M]) + (|G| - [G : M']) = |S(M) \cup S(M')| \le |G| - 1.$$
On the other hand, $|M| \ge 2$ and $|M'| \ge 2$ give $2[G : M] \le |G|$ and $2[G : M'] \le |G|$, whence $(|G| - [G : M]) + (|G| - [G : M']) \ge |G|$, a contradiction. $\square$

### 5.3 Strong induction and assembly of Theorem 1

**Theorem 5.4 (Pazderski's necessity criterion; $(2) \Rightarrow (3)$)** (*Lean:* `PropertyD.isNilpotent_of_not_pazderski`).
*Every finite group $G$ whose order $|G|$ fails `PropertyD.PazderskiCondition` is nilpotent.*

*Proof.* We proceed by strong induction on $n = |G|$. Suppose for contradiction that $H$ is a minimal non-nilpotent counterexample of order $n$. By divisor heredity (`PropertyD.not_pazderski_of_dvd`) and the inductive hypothesis, every proper subgroup $K < H$ is nilpotent, and every quotient $H/N$ by a nontrivial normal subgroup $N \neq \{1\}$ is nilpotent.

By Lemma 5.3 (`PropertyD.not_isSimple_of_proper_subgroups_nilpotent`), $H$ has a nontrivial proper normal subgroup $N \trianglelefteq H$. Then $N$ is nilpotent. Pick a prime $p \mid |N|$ and let $P_0$ be the unique Sylow $p$-subgroup of $N$. For any $g \in H$, conjugation by $g$ restricts to an automorphism of $N$ that maps $P_0$ to a $p$-subgroup of $N$ of the same order, hence into the unique Sylow $p$-subgroup $P_0$; thus $P_0$ is a nontrivial normal $p$-subgroup of $H$.

Let $K := C_H(P_0) \trianglelefteq H$. By Lemma 5.2 (`PropertyD.isPGroup_quotient_centralizer_of_not_pazderski`), $H/K$ is a $p$-group. We consider two cases.

- *Case 1: $K = H$.* Then $P_0 \le Z(H)$, so $Z(H) \neq \{1\}$. By the inductive hypothesis on quotients, $H / Z(H)$ is nilpotent, which implies $H$ is nilpotent, a contradiction.
- *Case 2: $K < H$.* By the inductive hypothesis on proper subgroups, $K$ is nilpotent. We show that every Sylow subgroup of $H$ is normal in $H$:
  - *Step A ($q \neq p$):* Let $q \neq p$ be prime and let $R \in \mathrm{Syl}_q(H)$. For every $x \in R$, the order of the image of $x$ in $H/K$ divides both a power of $p$ (since $H/K$ is a $p$-group) and a power of $q$ (since $x \in R$), hence equals $1$. Thus $R \le K$. Because $K$ is nilpotent, $K$ has a unique Sylow $q$-subgroup $S_K$. Since $S_K$ is a $q$-subgroup of $H$, $|S_K| \le |R|$ by Sylow's theorem, while $R \le S_K$; hence $R = S_K$. This holds for every $R \in \mathrm{Syl}_q(H)$, so $H$ has a unique Sylow $q$-subgroup, which is therefore normal in $H$.
  - *Step B (Sylow $p$-subgroups):* Let $P \in \mathrm{Syl}_p(H)$. We prove $N_H(P) = H$ by showing $v_r(|H|) \le v_r(|N_H(P)|)$ for every prime $r$. For $r = p$, this follows from $P \le N_H(P)$. For any prime $r \neq p$, pick $Q \in \mathrm{Syl}_r(H)$; by Step A, $Q \trianglelefteq H$. Applying Lemma 5.2 to $Q \trianglelefteq H$ shows that $H / C_H(Q)$ is an $r$-group. Since $P$ is a $p$-group with $p \neq r$, every element of $P$ maps trivially to $H / C_H(Q)$, giving $P \le C_H(Q)$. Hence every $y \in Q$ commutes with every element of $P$, so $Q \le N_H(P)$ and therefore $v_r(|H|) = v_r(|Q|) \le v_r(|N_H(P)|)$. Thus $|N_H(P)| = |H|$, so $N_H(P) = H$ and $P \trianglelefteq H$.

Since every Sylow subgroup of $H$ is normal in $H$, $H$ is nilpotent, a contradiction. $\square$

*Proof of Theorem 1.* Combining Lemma 2.1 ($(1) \Rightarrow (2)$), Theorem 5.4 ($(2) \Rightarrow (3)$), and Theorem 4.2 ($(3) \Rightarrow (1)$) establishes the three-way equivalence `PropertyD.problem7_1_tfae`, from which `PropertyD.das_problem_7_1` ($(1) \Leftrightarrow (2)$) and `PropertyD.hasPropertyD_noncyclic_order_iff` ($(1) \Leftrightarrow (3)$) follow immediately. $\blacksquare$

---

## 6. Cross-reference table

| Mathematical result | Lean file | Declaration (`PropertyD.*`) |
|---|---|---|
| Core definitions | `Challenge.lean`, `PropertyD/Defs.lean` | `PropertyD.HasPropertyD`, `PropertyD.PazderskiCondition` |
| Normal preimage/image, isomorphism & quotient closure (Das Lemma 2.1(1)) | `PropertyD/Defs.lean` | `PropertyD.normal_comap`, `PropertyD.normal_map_of_surjective`, `PropertyD.hasPropertyD_of_mulEquiv`, `PropertyD.hasPropertyD_quotient`, `PropertyD.hasPropertyD_of_surjective` |
| Finite cyclic groups have property $\mathcal{D}$ | `PropertyD/Defs.lean` | `PropertyD.subgroup_eq_of_card_eq_of_isCyclic`, `PropertyD.hasPropertyD_of_isCyclic` |
| Lemma 2.1 (Finite $p$-groups & nilpotent groups; Das Lemma 2.1(4)) | `PropertyD/Defs.lean` | `PropertyD.exists_le_isCoatom_of_lt_top`, `PropertyD.isCyclic_of_isPGroup_hasPropertyD`, `PropertyD.isCyclic_pi_of_pairwise_coprime`, `PropertyD.isCyclic_of_isNilpotent_hasPropertyD` |
| Cyclicity of the center (Das Lemma 2.1(3), center part) | `PropertyD/Defs.lean` | `PropertyD.isCyclic_center_of_hasPropertyD` |
| Proposition 2.2 (Normal Hall extension; Das Theorem 5.1 / Remark 5.2) | `PropertyD/Defs.lean` | `PropertyD.hasPropertyD_of_normal_hall` |
| Corollary 2.3 (Coprime direct products; Das Corollary 5.3) | `PropertyD/Defs.lean` | `PropertyD.hasPropertyD_prod_of_coprime` |
| Prime cyclotomic polynomial & multiplicative order | `PropertyD/GaloisRing.lean` | `PropertyD.cyclotomicPrime`, `PropertyD.cyclotomicPrime_mul_X_sub_one`, `PropertyD.cyclotomicPrime_natDegree`, `PropertyD.cyclotomicPrime_monic`, `PropertyD.orderOf_prime_zmod_pos`, `PropertyD.dvd_pow_orderOf_sub_one` |
| Polynomial lifting helpers | `PropertyD/GaloisRing.lean` | `PropertyD.liftPolyZMod`, `PropertyD.liftPolyZMod_map`, `PropertyD.liftMonicZMod`, `PropertyD.liftMonicZMod_monic`, `PropertyD.liftMonicZMod_natDegree`, `PropertyD.liftMonicZMod_map`, `PropertyD.exists_eq_C_mul_of_map_zmod_eq_zero` |
| Lemma 3.1 (Irreducible factor of $\Phi_q$ over $\mathbb{F}_p$) | `PropertyD/GaloisRing.lean` | `PropertyD.exists_irred_factor_cyclotomicPrime` |
| Lemma 3.2 (Elementary Hensel lifting in $\mathbb{Z}[X]$) | `PropertyD/GaloisRing.lean` | `PropertyD.hensel_lift_int` |
| Galois ring construction $\mathrm{GR}(p^m, k)$ | `PropertyD/GaloisRing.lean` | `PropertyD.GaloisRingData`, `PropertyD.exists_galoisRingData`, `PropertyD.GaloisRing`, `PropertyD.galoisRoot` |
| Theorem 3.3 (Structure, ideal chain, cardinalities, $\alpha$-invariant subgroups) | `PropertyD/GaloisRing.lean` | `PropertyD.galoisRing_p_pow_eq_zero`, `PropertyD.galoisRing_card`, `PropertyD.galoisRoot_sum_eq_zero`, `PropertyD.galoisRoot_pow_eq_one`, `PropertyD.galoisRoot_ne_one`, `PropertyD.galoisModP`, `PropertyD.galoisModP_root`, `PropertyD.galoisModP_of`, `PropertyD.galoisModP_surjective`, `PropertyD.galoisModP_eq_zero_iff`, `PropertyD.galoisRing_isUnit_of_not_mem_span_p`, `PropertyD.galoisRing_exists_p_pow_mul_unit`, `PropertyD.galoisRing_ideal_eq_span_p_pow`, `PropertyD.galoisRing_card_span_p_pow`, `PropertyD.galoisRing_addSubgroup_is_ideal` |
| Cyclic `Multiplicative (ZMod n)` helpers | `PropertyD/Construction.lean` | `PropertyD.isCyclic_multiplicative_zmod`, `PropertyD.nat_card_multiplicative_zmod` |
| Theorem 4.1 (Core $p^a q^b$ semidirect product) | `PropertyD/Construction.lean` | `PropertyD.exists_nonabelian_propertyD_prime_power_pair` |
| Theorem 4.2 (Full sufficiency $(3) \Rightarrow (1)$) | `PropertyD/Construction.lean` | `PropertyD.exists_noncyclic_hasPropertyD_of_pazderski` |
| Divisor heredity of $\neg\,\mathrm{PazderskiCondition}$ | `PropertyD/Necessity.lean` | `PropertyD.not_pazderski_of_dvd` |
| Lemma 5.1 (Fixed-point prime-order automorphism) | `PropertyD/Necessity.lean` | `PropertyD.prime_dvd_pow_sub_one_of_aut_pGroup` |
| Lemma 5.2 (Centralizer quotient is a $p$-group) | `PropertyD/Necessity.lean` | `PropertyD.normal_centralizer_of_normal`, `PropertyD.isPGroup_quotient_centralizer_of_not_pazderski` |
| Lemma 5.3 (Schmidt–Iwasawa counting argument) | `PropertyD/Necessity.lean` | `PropertyD.not_isSimple_of_proper_subgroups_nilpotent` |
| Theorem 5.4 (Pazderski's necessity criterion $(2) \Rightarrow (3)$) | `PropertyD/Necessity.lean` | `PropertyD.isNilpotent_of_not_pazderski` |
| Theorem 1 (Three-way equivalence $(1) \Leftrightarrow (2) \Leftrightarrow (3)$) | `PropertyD/Necessity.lean` | `PropertyD.problem7_1_tfae` |
| Theorem 1 (Das Problem 7.1 & arithmetic characterization) | `Challenge.lean`, `PropertyD/Necessity.lean` | `PropertyD.das_problem_7_1`, `PropertyD.hasPropertyD_noncyclic_order_iff` |

---

## 7. References and verification note

- A. Das, *Finite groups with no two normal subgroups of the same order*, `arXiv:2611.36043v1` (26 November 2026). [arXiv:2611.36043v1](https://arxiv.org/abs/2611.36043v1)
- M. Tărnăuceanu, *On finite groups without normal subgroups of the same order*, Memoriile Secțiilor Științifice ale Academiei Române, Ser. IV, Tome **XXVIII** (2005), 17–20 (MR 2360443 / 2008i:20023, Zbl 1469.20021).
- G. Pazderski, *Die Ordnungen, zu denen nur Gruppen mit gegebener Eigenschaft gehören*, Arch. Math. **10** (1959), 331–343. [DOI: 10.1007/BF01240807](https://doi.org/10.1007/BF01240807)
- J. Pakianathan and K. Shankar, *Nilpotent Numbers*, Amer. Math. Monthly **107** (2000), 631–634. [DOI: 10.1080/00029890.2000.12005248](https://doi.org/10.1080/00029890.2000.12005248) (JSTOR: [DOI: 10.2307/2589118](https://doi.org/10.2307/2589118))

**Literature and novelty note.** Tărnăuceanu (2005) earlier studied the same class of finite groups without two normal subgroups of the same order. Because the full text of Tărnăuceanu (2005) was not publicly accessible online during preparation of this package and was not directly inspected, novelty of the Galois-ring sufficiency construction is stated relative to publicly indexed sources checked on 2026-11-30 and left open globally.

**Verification and disclosure.** The complete formalization in `Challenge.lean`, `Solution.lean`, and `PropertyD/*.lean` compiles sorry-free under Lean `v4.35.0` using only the standard axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for Palomar Comparator verification (`comparator.json`). The proof and Lean formalization were developed with AI assistance under human supervision and have been reviewed by automated agents; they have not yet undergone independent human peer review.
