---
title: "Hemispheres and many copies: an introduction to curved tensor-power Pólya inequalities"
description: "A plain-language introduction to the research paper on Pólya inequalities for high powers of curved manifolds, and to the special role of dimension six."
author: "Michaël Perreault"
date: "2026-12-27"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Hemispheres and many copies"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** A drum has a list of pure tones. Pólya conjectured in 1961 that a simple volume formula always bounds how many tones lie below a given pitch. On curved spaces the bound can fail. This text explains, without assuming training in analysis, a research paper that asks what happens when a curved space is multiplied by itself many times. The answer is read off from the way heat leaves the space. For round hemispheres the answer is complete: many copies repair the bound up to dimension six, and nothing repairs it from dimension seven on.

**Keywords.** Pólya's conjecture, eigenvalues, heat trace, hemispheres, product spaces.

*Version 1.0.1, 2026-12-27. DOI: [10.5281/zenodo.25672384](https://doi.org/10.5281/zenodo.25672384). This text is licensed under CC BY 4.0.*

# Counting tones {#sec.tones}

Strike a drum held still along its edge and it sounds a mixture of pure tones. Each tone has an energy, which is the square of its frequency in suitable units. The energies form a list
$$0<\lambda_1\le\lambda_2\le\lambda_3\le\cdots$$
that grows without end. (With a free edge, a constant tone at energy zero is also present.) The shape of the drum determines the list. The same mathematics applies in any number of dimensions, and on curved spaces as well as flat ones.

Fix an energy $\Lambda$ and count the tones with energy at most $\Lambda$. Call this number $N(\Lambda)$. In 1911 Hermann Weyl found that for large $\Lambda$ the count is close to a formula $W(\Lambda)$ that uses only the dimension and the volume of the space. The shape enters only in smaller corrections.

In 1961 George Pólya [Pol61] proposed something bolder. For a flat drum held still along its edge, he conjectured that $N(\Lambda)\le W(\Lambda)$ at every energy, not only approximately and not only at high energy. For a flat drum with a free edge he conjectured the opposite inequality, $N(\Lambda)\ge W(\Lambda)$. The first case is called the Dirichlet problem and the second the Neumann problem. Both are known for shapes that tile space [Pol61, Kel66] and for balls [FLPS23, FLPS26]. For a general flat shape they remain unproved.

# A curved drum that breaks the rule {#sec.break}

Take the surface of a round ball and cut it along the equator. Each half is a hemisphere. The same can be done with a sphere of any dimension $d$, and we write $S^d_+$ for the result. It is a curved drum whose edge is the equator, and all its tones are known exactly.

For $d=2$, the ordinary hemisphere held still along its equator, Pólya's bound holds [BB80]. In dimension three, again held still along the equator, it fails. There the energies are $3, 8, 15, 24$ and so on, and they occur $1, 3, 6, 10$ times. The Weyl formula is $W(\Lambda)=\Lambda^{3/2}/6$. The next table compares the two.

| Energy $\Lambda$ | 3 | 8 | 15 | 24 |
|:--|:-:|:-:|:-:|:-:|
| Tones counted, $N$ | 1 | 4 | 10 | 20 |
| Weyl formula, $W$ | 0.87 | 3.77 | 9.68 | 19.60 |

The count is slightly too high each time a new energy is reached. This never stops, although the relative excess shrinks. Freitas, Mao and Salavessa [FMS25] showed that with a fixed edge the bound breaks at every distinct energy level in every dimension $d\ge3$, starting at the lowest tone.

# Many copies {#sec.copies}

Now multiply the space by itself. A point of the product of two copies is a pair of points, one in each copy. A square is the product of two intervals in the same way. A tone of the product is made of one tone from each copy, and its energy is the sum of the two energies.

With $n$ copies of $S^3_+$ the volume is raised to the power $n$ and the dimension becomes $3n$. The Weyl formula changes accordingly, and we can ask again whether it bounds the count. We call $n$ a *good power* if it does so at every energy.

For two copies of $S^3_+$ the formula becomes $W(\Lambda)=\pi\Lambda^3/384$. The lowest energy is $3+3=6$. It occurs once, and $W(6)$ is about $1.77$. The next energy is $3+8=11$. By then there are $7$ tones, against a bound of about $10.9$. The bound now has room to spare, and the paper proves that it holds at every energy. The defect of one copy has disappeared.

![Tones counted, divided by the Weyl formula. The bound holds where the curve stays at or below 1. Left: dimension three, where one copy fails and two copies succeed. Right: dimension seven, where one, two and three copies all fail.\label{fig:heal}](../figures/fig2_s3_healing_vs_s7_breakdown.png){width=90%}

<!-- audio-description
The figure has two panels. The left panel is for the three-dimensional hemisphere. The ratio for one copy jumps above one at each eigenvalue, and the ratio for two copies stays below one. The right panel is for the seven-dimensional hemisphere. The ratio goes above one for one, two and three copies.
-->

It would be natural to guess that enough copies always help. Figure \ref{fig:heal} shows that this is wrong. In dimension seven the lowest tone of $n$ copies has energy $7n$. At that energy the Weyl formula gives less than $0.865^n$, which is below 1, while at least one tone is present. More copies make the failure worse.

# Heat decides {#sec.heat}

What separates dimension three from dimension seven? The answer in the paper is a test that uses only one copy.

Place a unit point source of heat at one point, hold the edge at temperature zero, wait a time $t$, measure the heat density returning to that starting point, and integrate over the whole space. The result is the heat trace
$$\Theta(t)=e^{-t\lambda_1}+e^{-t\lambda_2}+e^{-t\lambda_3}+\cdots.$$
If the count of tones followed the Weyl formula exactly, the heat trace would equal
$$c(t)=\frac{|M|}{(4\pi t)^{d/2}},$$
where $|M|$ is the volume and $d$ the dimension.

> **Main theorem, Dirichlet case.** Let the space be compact and smooth of dimension $d\ge2$ with a smooth nonempty edge. Some power of the space is good if and only if $\Theta(t)<c(t)$ at every time $t>0$. In that case all powers from some point on are good.

For a free edge the same statement holds with both inequalities reversed.

One half of the theorem has a short explanation. For $n$ copies the heat trace is $\Theta(t)^n$ and the comparison term is $c(t)^n$. If the count never exceeds the Weyl formula, then near energy zero there are no tones below the first positive energy while the Weyl formula is positive, so the gap $W_n-N_n$ is strictly positive on an interval; integrating against $e^{-t\Lambda}$ forces $\Theta(t)^n<c(t)^n$ strictly at every time $t>0$. (For a free edge, the zero tone keeps the count at least $1$ while the Weyl formula approaches $0$, forcing $\Theta(t)^n>c(t)^n$ strictly.) Therefore equality $\Theta(t)=c(t)$ even at a single time rules out every power.

The other half is harder. Suppose heat always stays strictly below its comparison term. For a fixed edge, the count for $n$ copies is controlled in two ranges of energy. At low energy, up to a fixed multiple $Bn$ of $n$, the heat trace gives a gain that grows exponentially with $n$. From $Bn$ onward, averaged counts (Riesz means) together with the single-factor remainder give a gain from the edge, because a drum held at its edge has fewer tones than its volume suggests. For a free edge, a third intermediate range bridges low and high energy using a tilted probability average.

The proof shows that a first good power exists, but it does not say how large it is.

# When heat behaves well {#sec.well}

Some kinds of curvature guarantee the heat condition.

- **Edge held still, curvature never positive.** In a simply connected complete space whose curvature is nowhere positive, heat spreads at least as fast as in flat space [DGM76]. Every smooth bounded region of such a space therefore satisfies the bound after enough copies.
- **Free edge, Ricci curvature never negative.** If in addition the edge is convex, heat stays near its starting point at least as much as in flat space [LY86]. The reversed bound then holds after enough copies.

A hemisphere held at its edge fits neither case. Its curvature is positive, so heat tends to linger, while the cold edge drains it. Which effect wins depends on the dimension.

![Heat trace divided by its comparison term, for hemispheres. Left: edge held still. The curves for dimensions seven and eight rise above 1 at intermediate times, so no power is good. Right: free edge.\label{fig:heat}](../figures/fig3_curved_heat_trace_criterion.png){width=90%}

<!-- audio-description
Two panels of curves against time. In the left panel the ratios for dimensions 3 and 6 stay below 1, while those for dimensions 7 and 8 dip below 1 near time zero, cross above 1 (near time 0.16 for dimension 7), peak near time 0.4, and fall again. In the right panel the ratios for dimensions 2, 3 and 4 start at 1 and increase.
-->

At very short times the cold edge always wins, as Figure \ref{fig:heat} shows. In dimension seven the ratio crosses above 1 near time $0.16$, peaks near time $0.4$, and exceeds 1 at time $1/2$.

# The complete answer for hemispheres {#sec.answer}

For hemispheres held at the edge, the paper finds every good power.

| Dimension $d$ | 2 | 3 | 4 | 5 | 6 | 7 or more |
|:--|:-:|:-:|:-:|:-:|:-:|:-:|
| First good power | 1 | 2 | 2 | 3 | 11 | none |

After the first good power, all later ones are good. Dimension six is the last one where copies help, and it needs eleven of them. With ten copies the count still exceeds the formula by more than six percent at energy 68. Figure \ref{fig:phase} shows the whole picture.

![Hemispheres held at the edge. Blue dots mark good powers and orange crosses mark powers that fail.\label{fig:phase}](../figures/fig1_hemisphere_phase_diagram.png){width=80%}

<!-- audio-description
A grid with the number of factors from 1 to 14 across and the dimension from 2 to 10 down. Blue dots mark powers where the inequality holds and orange crosses mark failures. The blue region starts at n = 1, 2, 2, 3, 11 in dimensions 2 to 6. Dimensions 7 and above are all crosses.
-->

With a free edge the picture is simpler. Every power is good in every dimension.

# Scope {#sec.scope}

The main theorem is about high powers of a space. It does not say that one copy satisfies the bound, and the three-dimensional hemisphere shows that one copy may fail while every higher power succeeds. The paper finds the first good power exactly for round hemispheres only. The paper does not prove Pólya's conjecture for any single flat shape.

# How the work is checked {#sec.check}

The proofs are written out in full in the paper. For hemispheres of dimension three to six, a finite range of energies is checked by a program that uses only whole numbers and fractions, so there is no rounding, and larger energies are covered by written proofs. The complete classification of hemispheres held at the edge, together with the necessity direction and the regime assembly of the main theorem, is also formally checked in the Lean 4 proof assistant. A separate program samples the heat curves as a cross-check and is not part of any proof. No human referee has examined the work.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), Grok (xAI) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Curved-Manifold Tensor-Power Pólya Inequalities and the Sharp Hemisphere Dichotomy*, Michaël Perreault. Research paper, version 1.0, 2026-12-26 (in the same archive as this text). It contains the full statements, proofs, verification scripts, and figures.

# References {#sec.refs .unnumbered}

- **[BB80]** P. Bérard, G. Besson, *Spectres et groupes cristallographiques. II: domaines sphériques*, Ann. Inst. Fourier **30** (1980), no. 3, 237-248, doi:10.5802/aif.800.
- **[DGM76]** A. Debiard, B. Gaveau, E. Mazet, *Théorèmes de comparaison en géométrie riemannienne*, Publ. Res. Inst. Math. Sci. **12** (1976), no. 2, 391-425, doi:10.2977/prims/1195190722.
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for higher-dimensional Neumann balls*, arXiv:2607.29305 (2026).
- **[FMS25]** P. Freitas, J. Mao, I. Salavessa, *Pólya-type inequalities on spheres and hemispheres*, Ann. Inst. Fourier **75** (2025), no. 3, 979-1051, doi:10.5802/aif.3657, arXiv:2204.07277.
- **[Kel66]** R. Kellner, *On a theorem of Pólya*, Amer. Math. Monthly **73** (1966), no. 8, 856-858, doi:10.2307/2314181.
- **[LY86]** P. Li, S.-T. Yau, *On the parabolic kernel of the Schrödinger operator*, Acta Math. **156** (1986), 153-201, doi:10.1007/BF02399203.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
