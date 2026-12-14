# A Kernel-Checked Derivation of the Size-6 Automorphism Rho, with Explicit Coefficient Transport

## Abstract

We formalize the modular coefficient bookkeeping for Pollard rho on orbits of size six and verify affine commutation with the order-three map on short Weierstrass curves with $j=0$. The Lean development proves transport and additive-step identities and gives a counterexample to commutation for normalized coordinate pairs outside a common curve under an abstract inverse-oracle interface. It also proves a deterministic repetition bound on a finite state space. The automorphism quotient and its asymptotic birthday estimate follow established work on Pollard rho. [Duursma–Gaudry–Morain (1999)][dgm] · [Bos et al. (2014)][bos]

## 1. Prior work

The quotient method goes back to Wiener and Zuccherato and to Gallant, Lambert and Vanstone. Duursma, Gaudry and Morain treat the general automorphism construction, including the size-six elliptic-curve case. [Wiener–Zuccherato][wz] · [Gallant–Lambert–Vanstone][glv] · [Duursma–Gaudry–Morain][dgm]

| Topic | Prior work | Relation to this artifact |
| --- | --- | --- |
| Automorphism quotient and birthday estimate | [Duursma–Gaudry–Morain (1999), §3][dgm] | The random-mapping estimate on about `n/m` classes is `√(πn/(2m))`. |
| Six-element orbits on `y² = x³ + b` | [Duursma–Gaudry–Morain, §4.2][dgm] | The six representatives yield the theoretical factor `√6` relative to a walk on individual points. |
| Group structure and baseline for `√3` | [Bos et al. (2014), §2][bos] | An order-six generator gives the same group as the two generators `(λ, −1)` used here. By the Chinese remainder theorem, `C₃ × C₂ ≅ C₆`. The two-generator notation matches rotation and sign in `(j, sel, sgn)`. The factor `√3` uses negation-only rho as its baseline. |
| Well-defined iteration on orbits | [Duursma–Gaudry–Morain, §3.1][dgm] | Their example uses opposite points to show that matching by class alone may fail to make paths coalesce. The branch laws here express equivariance, which suffices for descent to the quotient. |
| Useless cycles | [Duursma–Gaudry–Morain, §3.2 and Prop. 31, §5.1–5.2][dgm] | They analyze short cycles, discuss mitigations, and report experimental gains of `1.88` and `2.23` in elliptic examples and `3.13` and `8.83` in hyperelliptic examples. The artifact records the prototype's roughly 2.6% restart rate as a separate observation. |
| secp256k1 birthday estimate | [Mayer (2016), §2.2 and Table 1][mayer] | Mayer writes the estimate as `√(πr/12)`, where `r` is the subgroup order, and compares it with the lower threshold `2¹⁰⁰`. |
| Scalar action of the automorphism and GLV | [Bos et al., §2][bos] and [Mayer, §2.2 and Table 3][mayer] | Bos et al. describe the order-six generator acting by a scalar with sixth power one. This development takes `λ` to be the scalar of the order-three map and `−λ` the scalar of the order-six generator. |

DGM credit [Wiener–Zuccherato (SAC 1998)][wz] and [Gallant–Lambert–Vanstone (2000)][glv] for earlier uses of automorphism classes. DGM tracks scalar coefficients in §2.1 and analyzes the representative-changing update at the point level in §3.2. The Lean artifact states and checks the corresponding two-coefficient identities, `transport_scalar`, `collision_eq`, and `step_transport_equivariant`, and gives concrete witnesses for coefficient desynchronization.

## 2. Automorphism action and birthday estimate

On a cyclic subgroup of odd prime order $n$, assume the map $\phi(x,y)=(\beta x,y)$ acts by a scalar $\lambda$ of order three. Together, $\lambda$ and negation generate the six multipliers $1,\lambda,\lambda^2,-1,-\lambda,-\lambda^2$. The Chinese remainder theorem identifies $C_3 \times C_2$ with $C_6$, generated here by $-\lambda$. Using $(\lambda,-1)$ as separate generators matches the rotation coordinate $j$ and sign coordinate `sgn` of the branch `(j, sel, sgn)`.

The nonidentity elements have orbits of size six. There are exactly $(n-1)/6$ such orbits, plus a singleton if the identity is included. In the random-mapping model, the expected first repeat on $M$ classes is asymptotic to $\sqrt{\pi M/2}$. The leading estimate is therefore $\sqrt{\pi n/12}$, corresponding to a reduction in the expected number of steps by a factor $\sqrt{6}$ relative to individual points and by $\sqrt{3}$ relative to negation alone. The Lean theorem [`quotient_walk_repeats`](EqvProof/Point.lean) gives a deterministic repeat among the first $M+1$ states of a map on `Fin M`. Applying the birthday estimate to a concrete walk requires a separate probabilistic argument. [Duursma–Gaudry–Morain, §§3 and 4.2](https://doi.org/10.1007/978-3-540-48000-6_10) · [Bos et al., §2](https://eprint.iacr.org/2013/734.pdf) · [Mayer, §2.2](https://www.coinfabrik.com/wp-content/uploads/2016/06/ECDSA-Security-in-Bitcoin-and-Ethereum-a-Research-Survey.pdf#page=4)

## 3. Explicit coefficient transport

For $Q=kG$, the stored pair $(a,b)$ represents $aG+bQ=(a+bk)G$. Multiplying the represented point by $w$ calls for the same multiplication on both coefficients modulo $n$.

- [`transport_scalar` and `collision_eq`](EqvProof/W.lean) formalize this identity and its consequence $a_1+b_1k \equiv w(a_2+b_2k)\pmod n$ when the first pair is the transport of the second.
- [`step_transport_equivariant`](EqvProof/W.lean) proves that transporting an additive update is equivalent to transporting both the state and the increment before adding. A step descends to the orbit space when the orbit of its output depends only on the input orbit. The branch rotation lemmas supply the stronger equivariance identity for the modeled increment.
- [`obstruction_counterexample`](EqvProof/W.lean) uses $n=7,\ k=3,\ w=2$. The pair $(1,1)$ represents $4$ modulo $7$. The scaled point requires scalar $1$. [`rho_bad_step_desync` and `rho_bad_step_iff`](EqvProof/Complete.lean) cover a separate update mismatch. Incrementing both coefficients adds $1+k$ to the represented scalar, while the modeled point update adds $1$.

## 4. Necessity lemma for the abstract field interface

The Lean theorem [`phiPt_addPt`](EqvProof/Point.lean) proves that $\phi(P+Q)=\phi(P)+\phi(Q)$ for normalized points on a common curve under the stated inverse-oracle and integral-domain hypotheses.

`FieldInvAxiom` imposes an inverse law only on nonzero residue classes. With $p=7,\ \beta=2,\ P=(0,0),\ Q=(0,1)$ and `invF 0 = 5`, using true inverses on the nonzero classes, affine addition takes the chord branch and obtains $P+Q=(4,1)$. Applying $\phi$ gives $(1,1)$, while $\phi(P)+\phi(Q)=(4,1)$. The Lean theorem [`phiPt_addPt_invF_zero_counterexample`](EqvProof/Point.lean) certifies the mismatch by `decide` and includes `FieldInvAxiom 7 invF7Counterexample`, proved for every natural input by reduction modulo seven. The [strengthened witness](EqvProof/Point.lean#L2525) proves every other hypothesis of `phiPt_addPt` and rules out any common curve parameter $b$. The two points would require $b\equiv0$ and $b\equiv1$ modulo seven, respectively. For points on the same curve with equal $x$, the curve equation gives $y_1^2=y_2^2$, so the inverse-pair or doubling case applies.

## 5. Branch behavior and reported measurements

For the branch based on the cubic character $\chi_3(x)=x^{(p-1)/3}$, the rotation exponent is defined by $\chi_3(\beta)=\beta^{d_3}$, so $d_3 \equiv (p-1)/3\pmod 3$. This gives $d_3=2$ when $p\equiv7\pmod9$ and $d_3=0$ when $p\equiv1\pmod9$. The latter case makes the character constant under $\phi$ and the prototype uses the index of the smallest orbit coordinate as a fallback.

The project reports machine-specific timings of about 10 ns for REDC, 42 ns for `u128 % p`, 2049 ns for the cubic-character exponentiation, 7.7 ns for the minimum-index operation, and a modeled break-even of 1059 ns. The reported rate of degenerate restarts is about 2.6% in the measured runs. The executable benchmark and measurement data are outside this Lean artifact. These figures are historical observations for the prototype.

## 6. Scope of the formalization

The package depends on Lean's bundled Init and Std libraries. Its 109 theorem declarations cover the following components.

| Module | Scope |
| --- | --- |
| [`EqvProof/Core.lean`](EqvProof/Core.lean) | Modular congruence and compatibility with addition and multiplication. |
| [`EqvProof/W.lean`](EqvProof/W.lean) | Six multiplier representatives, branch rotation, coefficient transport, and the additive-step identity. |
| [`EqvProof/Complete.lean`](EqvProof/Complete.lean) | Distinctness under stated hypotheses, scalar step invariants, and a coefficient-update mismatch. |
| [`EqvProof/Point.lean`](EqvProof/Point.lean) | Affine closure and commutation under the abstract field hypotheses, arithmetic checks for a small illustrative curve, deterministic repetition, and the inverse-oracle counterexample. |

The full elliptic-curve group axioms, the concrete field and subgroup hypotheses for the small curve, and an expected collision time for a particular walk remain outside the scope of the formalization. The published birthday expression is an asymptotic estimate in the random-mapping model. The checked finite-state bound concerns repetition of a state among the first $M+1$ visits to $M$ states.

## 7. Reproducing the verification

From the repository root, use [Lean with Elan](https://lean-lang.org/install/). The [toolchain file](lean-toolchain) selects [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0).

```sh
lake build
lake env lean -R . Check.lean
lake env leanchecker EqvProof EqvProof.Complete EqvProof.Point
```

[`Check.lean`](Check.lean) reports the main theorem statements and their axiom dependencies. The main affine theorem uses `propext`, `Quot.sound`, and `Classical.choice`. The strengthened counterexample depends only on `propext`. The proof sources contain no `sorry`, declared axioms, or `native_decide`.

The local `references/` directory is ignored by Git. The references below
provide links to the cited works.

## References

1. M. J. Wiener and R. J. Zuccherato. *Faster Attacks on Elliptic Curve Cryptosystems*. SAC 1998, LNCS 1556, 1999. [Publisher][wz]
2. R. P. Gallant, R. J. Lambert, and S. A. Vanstone. *Improving the Parallelized Pollard Lambda Search on Anomalous Binary Curves*. Mathematics of Computation 69, 1699–1705, 2000. [Publisher][glv]
3. I. Duursma, P. Gaudry, and F. Morain. *Speeding up the Discrete Log Computation on Curves with Automorphisms*. ASIACRYPT 1999, LNCS 1716, 103–121. [Publisher][dgm]
4. J. W. Bos, J. A. Halderman, N. Heninger, J. Moore, M. Naehrig, and E. Wustrow. *Elliptic Curve Cryptography in Practice*. Financial Cryptography and Data Security, LNCS 8437, 157–175, 2014. [Preprint][bos]
5. H. Mayer. *ECDSA Security in Bitcoin and Ethereum: a Research Survey*. CoinFabrik, revised June 28, 2016. [Report][mayer]

[wz]: https://doi.org/10.1007/3-540-48892-8_15
[glv]: https://doi.org/10.1090/S0025-5718-99-01119-9
[dgm]: https://doi.org/10.1007/978-3-540-48000-6_10
[bos]: https://eprint.iacr.org/2013/734.pdf
[mayer]: https://www.coinfabrik.com/wp-content/uploads/2016/06/ECDSA-Security-in-Bitcoin-and-Ethereum-a-Research-Survey.pdf
