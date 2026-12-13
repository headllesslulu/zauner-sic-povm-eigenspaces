# zauner-sic-povm-eigenspaces
A proposed proof of Zauner’s conjecture on SIC-POVMs in every finite dimension, establishing the prescribed Weyl–Heisenberg fiducial eigenspaces through finite quantum dilogarithms, Gaussian positivity and Galois transport. Includes Lean 4 lemmas and exact symbolic verification.

# Zauner’s conjecture on SIC-POVMs

**[Read the preprint](ZaunerEigenspaces.pdf)** · [LaTeX source](ZaunerEigenspaces.tex) · [Lean lemmas](ZaunerEigenspaces.lean) · [Exact identity checks](check_identities.py)

*The specified eigenspaces in Zauner’s conjecture* · December 13, 2026

This preprint proposes a proof that Weyl–Heisenberg SIC fiducials exist in the specific eigenspaces prescribed by Zauner. The key question is which eigenvalue acts on a fiducial line. An invariant rank-one projector identifies the line, but the eigenvalue disappears when the vector is multiplied by its adjoint.

**Review status** — The full argument awaits independent review. The Lean file formalizes selected lemmas. The paper supplies the analytic estimates and Galois argument and relies on arithmetic results from the cited preprints.

## Main claim

Let $Z$ be Zauner’s matrix with the phase in equation (3.9) of his thesis, and put $\omega=e^{2\pi i/3}$. Theorem 1.1 makes two assertions.

| Dimension | Claimed fiducial |
| --- | --- |
| Every integer $d\ge 2$ | A unit vector $f$ with $Zf=f$ |
| Additionally, when $d\equiv 2\pmod 3$ | A second unit vector $g$ with $Zg=\omega g$ |

For either vector $v$, the defining overlap condition is

$$
\left|\langle v,q^i p^j v\rangle\right|^2=\frac{1}{d+1}
\quad\text{for every nonzero }(i,j)\in(\mathbb Z/d\mathbb Z)^2,
$$

where $q$ is the phase operator and $p$ is the cyclic shift. Each orbit yields a symmetric informationally complete positive operator-valued measure (SIC-POVM). Corollary 1.2 shows that the $d^2$ effects $M_{ij}=v_{ij}v_{ij}^{*}/d$, with $v_{ij}=q^ip^jv$, sum to the identity and span the Hermitian matrices.

## Proof guide

1. **Construct the auxiliary line (§2).** Theorem 2.1 lists the arithmetic inputs for the finite quantum dilogarithm operator.
2. **Control the coefficients (§§3–4).** Three integer lifts determine the phases. The paper describes the lifts using a shtuka in characteristic 19 and gives a direct modular calculation. A double-sine inequality bounds the coefficients.
3. **Identify the eigenvalue (§§5–7).** A periodized Gaussian is fixed by $Z$. Pairing opposite interior labels on a triangular lattice gives a strictly positive contribution. The resulting nonzero pairing detects a fixed vector on the auxiliary line.
4. **Transfer the identity (§8).** Galois transport and a correction to the Weyl labels produce the stated eigenspace conditions. The paper handles dimensions 2 and 3 directly.

For background on SIC existence without prescribing an eigenspace, see §9.2 of the reciprocity manuscript and the separate Ozols project linked below.

## Reproduce the checks

Run these commands from the repository root. Check the supplied files before rebuilding the PDF, since local fonts and timestamps can change its hash.

```sh
sha256sum -c SHA256SUMS
python3 check_identities.py
lean -j1 ZaunerEigenspaces.lean
```

- **Python 3** uses only the standard library. Compare the 25 exact checks of phase identities, quadratic forms, shifts and rational bounds with [IdentityChecks.txt](IdentityChecks.txt).
- **Lean 4** imports only `Init`. The 11 lemmas cover residue sums, lattice estimates, series bounds and a fixed-line criterion under explicit hypotheses. [LeanCheck.txt](LeanCheck.txt) records a successful Lean 4.28.0-pre WebAssembly run and the source hash.

Neither check verifies Theorem 1.1 in full.

To rebuild the paper, run the following command three times with a TeX installation containing AMS, Latin Modern, mathtools, microtype, geometry, hyperref and bookmark.

```sh
pdflatex -halt-on-error ZaunerEigenspaces.tex
```

## Principal sources

- [Zauner, Quantum Designs](https://www.gerhardzauner.at/documents/gz-quantumdesigns.pdf), Section 3.4, especially equation (3.9), table (3.11) and page 65.
- [Radchenko and Wheeler, Real quadratic fields and finite quantum dilogarithms I](https://arxiv.org/abs/2609.21892v2), Theorems 1, 2, 7 and the proof of Proposition 5.
- [Stark units for real quadratic fields and reciprocity laws](https://www.danrad.net/papers/stark-reciprocity.pdf), October 4, 2026, Definition 1 and Proposition 7. Section 1 describes the preparation of this manuscript.
- [Ozols, SIC-existence](https://github.com/marozols/SIC-existence), in particular MainResults.lean.


## License

Original repository materials are licensed under the [Apache License 2.0](LICENSE).

