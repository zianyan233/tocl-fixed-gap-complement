# Complementing a single fixed-gap pattern: a direct proof of the double-exponential lower bound

[Zenodo archive](https://doi.org/10.5281/zenodo.25834627)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

An alternative proof of the known [Gelade–Neven Theorem 12(2)](https://www.cs.utexas.edu/~tocl/a/401neven.pdf#page=12). For every positive n, a four-letter expression of size 96n+591 testing for two ones exactly 12n+72 positions apart has no ordinary complement expression of size at most 2^(2^n). The proof also gives a separation theorem for a family of test prefixes. No priority claim. The same paper's §6 is a different question, indexed as tocl-block-width-regex-intersection.

已知定理 [Gelade–Neven 第 12(2) 定理](https://www.cs.utexas.edu/~tocl/a/401neven.pdf#page=12) 的另一证明。任意正整数 n，四字母表上大小 96n+591 的表达式检测恰相距 12n+72 位的两个 1；任何等价于其补集的普通正则式大小严格大于 2^(2^n)。另证测试前缀族的分离下界。不主张首创。库内 tocl-block-width-regex-intersection 是同文 §6 的另一问题。

## Verification

Lean 4.37.0, Std only, Key.lean. Thirteen axiom reports use only propext, Classical.choice and Quot.sound. Gap.separation, Gap.fixedGap, Gap.inputSize and Gap.tocl12_2 cover the separation argument, exact input size and full lower bound on Fin 4. Bijective renaming and literature comparisons are on paper. Tectonic 0.17.0 produced five pages.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Gelade and Neven · ACM TOCL 13(1), 4:1–4:19 (2012)](https://doi.org/10.1145/2071368.2071372)
- [Public journal manuscript · §4 Theorem 12(2), p. 12](https://www.cs.utexas.edu/~tocl/a/401neven.pdf#page=12)
- [STACS 2008 · Theorem 4.1(2), p. 332](https://arxiv.org/pdf/0802.2869#page=8)
- [Gruber and Holzer · IFIG Report 0901, Theorem 8](https://www.informatik.uni-giessen.de/reports/Report0901.pdf#page=8)
- [Gruber and Holzer · DLT 2009, 276–287](https://doi.org/10.1007/978-3-642-02737-6_22)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
