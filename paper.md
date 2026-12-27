---
title: "Curved-Manifold Tensor-Power Pólya Inequalities and the Sharp Hemisphere Dichotomy"
description: "A heat-trace criterion for sharp Pólya inequalities on high powers of a curved manifold, with the exact classification for round hemispheres."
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
header_title: "Curved tensor-power Pólya inequalities"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

**Abstract.** Let $M$ be a compact smooth Riemannian manifold with nonempty smooth boundary and dimension $d\ge2$. We prove that the sharp Dirichlet Pólya inequality holds on some power $M^{\times n}$ if and only if the heat trace of $M$ stays strictly below its Weyl term $(4\pi t)^{-d/2}|M|$ at every time $t>0$, and that it then holds on every power $n\ge n_0(M)$ at every energy. The Neumann statement is the same with the inequalities reversed. Equality at a single time rules out every power. The criterion gives eventual Dirichlet inequalities for all smooth bounded domains in Cartan-Hadamard manifolds, and eventual Neumann inequalities for manifolds with nonnegative Ricci curvature and convex boundary. For round unit hemispheres $S^d_+$ we determine every good power: the least good Dirichlet power is $1,2,2,3,11$ for $d=2,3,4,5,6$, all later powers are good, and for $d\ge7$ no power is good. For the Neumann problem every power is good in every dimension. The finite part of the classification is checked in exact integer arithmetic, and the complete Dirichlet hemisphere classification together with the heat-trace necessity and regime assembly of the main theorem are formally verified in Lean 4.

**Keywords.** Pólya's conjecture, Weyl law, heat trace, Riesz means, tensor powers, hemispheres, eigenvalue counting function.

**MSC 2020.** 58J50 (primary); 35P15, 35P20 (secondary).

*Version 1.0.1, 2026-12-27. DOI: [10.5281/zenodo.25672384](https://doi.org/10.5281/zenodo.25672384). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

## The question {#sec.question}

Let $(M,g)$ be a compact smooth Riemannian manifold of dimension $d\ge2$ with nonempty smooth boundary, volume $|M|$ and boundary measure $|\partial M|$. Let $N_1(\Lambda)$ count the eigenvalues at most $\Lambda$, with multiplicity, of the Laplacian $-\Delta_g$ with Dirichlet or Neumann condition. For Euclidean domains, Pólya [Pol61] conjectured that the leading Weyl term bounds the count at every energy, from above for Dirichlet and from below for Neumann. The conjecture is known for tiling domains [Pol61, Kel66] and for Euclidean balls, with either boundary condition [FLPS23, FLPS26]. It is open for general Euclidean domains.

On a curved manifold the same inequality makes sense but can be false. Freitas, Mao and Salavessa [FMS25, Theorem A(2)] showed that on the round hemisphere $S^d_+$ the Dirichlet inequality fails at the last index of every eigenvalue cluster (equivalently, at every distinct eigenvalue for the inclusive count) for every $d\ge3$. Freitas and Wang [FW25] determined which flat cylinders $\mathbb S^1\times[0,h]$ satisfy it. We ask what happens after taking Cartesian powers. Let $M^{\times n}$ carry the product metric, let $N_n(\Lambda)$ count the eigenvalues at most $\Lambda$ of its Laplacian, and put
$$W_n(\Lambda)=\frac{|M|^n\Lambda^{nd/2}}{(4\pi)^{nd/2}\,\Gamma(nd/2+1)} .\tag{1}$$
We call $n$ a *good power* if $N_n(\Lambda)\le W_n(\Lambda)$ for all $\Lambda\ge0$ (Dirichlet), or $N_n(\Lambda)\ge W_n(\Lambda)$ for all $\Lambda\ge0$ (Neumann). For smooth bounded Euclidean domains, all large powers are good, by the companion papers [Per26a] and [Per26b]. Here we give the exact criterion on curved manifolds and work it out completely for hemispheres.

## Main results {#sec.results}

Write $\Theta_M^D(t)$ and $\Theta_M^N(t)$ for the Dirichlet and Neumann heat traces $\sum_j e^{-t\lambda_j}$.

```{=latex}
\begin{theorem}[Heat-trace equivalence]\label{thm:main}
```
Let $(M,g)$ be a compact smooth Riemannian manifold of dimension $d\ge2$ with nonempty smooth boundary. It may be disconnected, and it may have closed components. For the Dirichlet problem the following are equivalent.

(i) Some power $n\ge1$ is good.

(ii) $\Theta_M^D(t)<(4\pi t)^{-d/2}|M|$ for every $t>0$.

(iii) There is $n_0=n_0(M,g)$ such that every power $n\ge n_0$ is good.

For the Neumann problem the same equivalence holds with (ii) replaced by $\Theta_M^N(t)>(4\pi t)^{-d/2}|M|$ for every $t>0$. In that case, for $n\ge n_0$, one has $N_n(\Lambda)>W_n(\Lambda)$ for all $\Lambda\ge0$, and for $\Lambda>0$ this remains true if only eigenvalues strictly below $\Lambda$ are counted.
```{=latex}
\end{theorem}
```

<!-- statement
id: thm.main
label: PROVED
-->

In particular, equality in (ii) at one single time makes every power $n\ge1$ bad. The two-term heat expansion gives (ii) for small $t$ on every $M$ with boundary, and large $t$ is governed by the bottom of the spectrum, so (ii) is a condition on a compact range of times. The threshold $n_0$ comes from a compactness argument and is not made explicit in general.

```{=latex}
\begin{corollary}[Cartan-Hadamard domains, Dirichlet]\label{cor:ch}
```
Let $X$ be a complete simply connected Riemannian manifold of sectional curvature $\le0$ and dimension $d\ge2$, and let $M\subset X$ be the closure of a nonempty relatively compact open set with smooth boundary. Then every power $n\ge n_0(M)$ is good for the Dirichlet problem. No convexity of the boundary is assumed.
```{=latex}
\end{corollary}
```

<!-- statement
id: cor.ch
label: PROVED
-->

```{=latex}
\begin{corollary}[Nonnegative Ricci curvature, Neumann]\label{cor:ric}
```
Let $M$ be compact and smooth of dimension $d\ge2$, with $\mathrm{Ric}\ge0$ and nonempty convex boundary, that is, $\mathrm{II}(X,X)=\langle\nabla_X\nu,X\rangle\ge0$ for all $X$ tangent to $\partial M$, where $\nu$ is the outward unit normal. Then every power $n\ge n_0(M)$ is good for the Neumann problem.
```{=latex}
\end{corollary}
```

<!-- statement
id: cor.ric
label: PROVED
-->

The convexity hypothesis concerns the full second fundamental form. Nonnegative mean curvature alone does not provide the boundary sign used by the gradient estimate in the proof below.

```{=latex}
\begin{theorem}[Dirichlet classification of hemispheres]\label{thm:hemi}
```
Let $S^d_+$ be the round unit hemisphere, $d\ge2$. For the Dirichlet problem the set of good powers is $\{n:n\ge n_0(d)\}$ with

| $d$ | 2 | 3 | 4 | 5 | 6 | $\ge7$ |
|:--|:-:|:-:|:-:|:-:|:-:|:-:|
| $n_0(d)$ | 1 | 2 | 2 | 3 | 11 | none |

where "none" means that no power $n\ge1$ is good.
```{=latex}
\end{theorem}
```

<!-- statement
id: thm.hemi
label: PROVED
-->

```{=latex}
\begin{theorem}[Neumann hemispheres]\label{thm:hemiN}
```
For every $d\ge2$ and every $n\ge1$, the power $(S^d_+)^{\times n}$ is good for the Neumann problem, also when only eigenvalues strictly below $\Lambda>0$ are counted. For $n\ge2$ and $\Lambda>0$ the inequality is strict.
```{=latex}
\end{theorem}
```

<!-- statement
id: thm.hemiN
label: PROVED
-->

The one-copy cases are known: Bérard and Besson [BB80] for $d=2$ with both boundary conditions, and [FMS25, Theorem A(2)] for the Neumann problem in every dimension and for the Dirichlet failure at $n=1$, $d\ge3$ at every distinct eigenvalue. The new content of Theorem \ref{thm:hemi} is the behaviour of the powers.

![Dirichlet problem on $(S^d_+)^{\times n}$. Dimension 6 is the last one with any good power, and its first good power is 11.\label{fig:phase}](figures/fig1_hemisphere_phase_diagram.png){width=84%}

<!-- audio-description
A grid with the number of factors from 1 to 14 across and the dimension from 2 to 10 down. Blue dots mark powers where the inequality holds and orange crosses mark failures. The blue region starts at n = 1, 2, 2, 3, 11 in dimensions 2 to 6. Dimensions 7 and above are all crosses.
-->

Figure \ref{fig:phase} displays the sharp cutoff at $d=6$, beyond which the Dirichlet inequality fails at every power.

## Relation to earlier work {#sec.earlier}

Laptev [Lap97] introduced the use of Riesz means on product domains in the Euclidean setting, and showed that Pólya's inequality passes to a product when one factor of dimension at least two satisfies it. He and Wang [HW26] proved Pólya's conjecture for thin products under the hypotheses of their theorem. The passage from first Riesz means to higher ones is due to Aizenman and Lieb [AL78]. Two-term asymptotics for Riesz means, in far lower regularity than we need, are due to Frank and Larson [FL25]. Buoso, Luzzini, Provenzano and Stubbe [BLPS23, Theorem 4.2.5] proved the sharp first Riesz mean bound on $S^d_+$ for $d=3,4,5$ and found that it fails for $d\ge6$. The classification in Theorem \ref{thm:hemi} does not depend on their theorem, since the higher Riesz means used there are certified directly, while Proposition \ref{prop:descent} invokes it. The heat kernel comparisons behind the two corollaries are due to Debiard, Gaveau and Mazet [DGM76] and to Li and Yau [LY86].

# Notation and comparison of Riesz means {#sec.notation}

Set $p=d/2$, $h=p-\tfrac12$, $V=|M|$, $A=|\partial M|$, and $\sigma=-1$ for Dirichlet, $\sigma=+1$ for Neumann. For a locally finite positive measure $\mu$ on $[0,\infty)$ let
$$R_g(\mu;u)=\int_{[0,u]}(u-\tau)^g\,d\mu(\tau),\qquad L_{g,a}=\frac{\Gamma(g+1)}{(4\pi)^{a/2}\,\Gamma(g+1+a/2)}\qquad(g\ge0,\ a\ge0),$$
so $R_0(\mu;u)=\mu([0,u])$. For $a>0$ let $w_a$ be the measure with density $\tau^{a/2-1}/((4\pi)^{a/2}\Gamma(a/2))$, and let $w_0=\delta_0$. Its Laplace transform is $(4\pi t)^{-a/2}$. Hence $w_a*w_b=w_{a+b}$ and $R_g(w_a;u)=L_{g,a}u^{g+a/2}$.

Let $\mu$ be the eigenvalue counting measure of $M$. The Laplacian on $M^{\times n}$ is the one defined by the product quadratic form, so the boundary condition is imposed separately in each factor. Products of eigenfunctions form an orthonormal basis, corners included, and the counting measure of $M^{\times n}$ is $\mu^{*n}$. Therefore
$$N_n(\Lambda)=R_0(\mu^{*n};\Lambda),\qquad W_n(\Lambda)=V^nL_{0,nd}\Lambda^{np}=R_0\big((Vw_d)^{*n};\Lambda\big),$$
the heat trace of $M^{\times n}$ is $\Theta(t)^n$, and the Weyl heat term is $c(t)^n$ with $c(t)=V(4\pi t)^{-p}$.

```{=latex}
\begin{lemma}[Comparison]\label{lem:comp}
```
Suppose $R_1(\mu;u)\le R_1(\nu;u)$ for all $u\ge0$. Then $R_g(\mu;u)\le R_g(\nu;u)$ for all $g\ge1$ and $u\ge0$, and $R_g(\mu^{*m};u)\le R_g(\nu^{*m};u)$ for all $m\ge1$, $g\ge1$ and $u\ge0$.
```{=latex}
\end{lemma}
```

<!-- statement
id: lem.comp
label: PROVED
-->

*Proof of Lemma \ref{lem:comp}.* For $g>1$ and $0\le\tau\le u$ we have $(u-\tau)^g=g(g-1)\int_0^u(u-r)^{g-2}(r-\tau)_+\,dr$. Integrating in $\tau$ writes $R_g$ as a positive average of $R_1$. For convolutions, $R_g(\mu*\rho;u)=\int_{[0,u]}R_g(\mu;u-r)\,d\rho(r)$ for every positive measure $\rho$, so the factors can be replaced one at a time. $\square$

# Two-term asymptotics of the first Riesz mean {#sec.riesz}

We use two standard facts. The first is the one-term Weyl law with sharp remainder, valid on every compact smooth manifold with smooth boundary, for both conditions and without any assumption on billiards:
$$|N_1(u)-VL_{0,d}u^p|\le C(1+u)^h\qquad(u\ge0),\tag{2}$$
due to Seeley [See78, See80], Pham The Lai [Pha81] and Ivrii [Ivr80]; see also [Ivr16, Section 3.1]. It holds for the count strictly below $u$ as well. The second is the short-time heat expansion
$$\Theta(t)=(4\pi t)^{-p}\Big(V+\sigma\tfrac{\sqrt\pi}{2}A\sqrt t+O(t)\Big)=c(t)+\sigma\tfrac A4(4\pi t)^{-h}+O(t^{1-p}).\tag{3}$$

```{=latex}
\begin{lemma}[Two-term first Riesz mean]\label{lem:R}
```
As $u\to\infty$,
$$R_1(\mu;u)=VL_{1,d}u^{p+1}+\sigma\frac A4L_{1,d-1}u^{h+1}+o(u^{h+1}).$$
```{=latex}
\end{lemma}
```

<!-- statement
id: lem.R
label: PROVED
-->

*Proof of Lemma \ref{lem:R}.* Let $E(u)=N_1(u)-VL_{0,d}u^p$ and $E_U(x)=U^{-h}E(Ux)$. By (2), $|E_U(x)|\le C(1+x)^h$ for all $U\ge1$ and $x\ge0$. By (3), $t\int_0^\infty e^{-tu}E(u)\,du=\Theta(t)-c(t)=\sigma\frac A4(4\pi t)^{-h}+O(t^{1-p})$. Put $t=s/U$ and let $U\to\infty$. For each fixed $s>0$,
$$\int_0^\infty e^{-sx}E_U(x)\,dx\longrightarrow e_0\int_0^\infty e^{-sx}x^h\,dx,\qquad e_0=\sigma\frac A4L_{0,d-1}.\tag{4}$$
We claim that (4) remains true with $e^{-sx}$ replaced by the indicator function of $[0,1]$. All the functions $E_U$, and the limit $e_0x^h$, are bounded by $C(1+x)^h$. It is therefore enough to approximate the indicator, in $L^1((1+x)^h\,dx)$, by finite linear combinations of $e^{-x},e^{-2x},\dots$. First approximate it by a continuous compactly supported $\varphi$. With $z=e^{-x}$ we have $\varphi=z\psi(z)$, where $\psi$ is continuous on $[0,1]$ and vanishes near $z=0$. By Weierstrass there is a polynomial $P$ with $|\psi-P|\le\varepsilon$ on $[0,1]$, so $|\varphi-zP(z)|\le\varepsilon e^{-x}$, and $zP(z)$ is of the required form. This proves the claim. Hence $U^{-h-1}\int_0^UE(u)\,du\to e_0/(h+1)=\sigma\frac A4L_{1,d-1}$. Since $R_1(\mu;U)=\int_0^UN_1(u)\,du$, the lemma follows. $\square$

```{=latex}
\begin{remark}[What the expansions do not say]\label{rem:heat}
```
For fixed $n$, (3) gives $\Theta(t)^n=(4\pi t)^{-np}\big(V^n+\sigma\tfrac{\sqrt\pi}2nAV^{n-1}\sqrt t+O(t)\big)$. The order $t$ term collects the scalar curvature, the mean curvature of the boundary, and the interaction of pairs of boundary faces. It is not uniform in $n$, and it does not imply an unsmoothed two-term law for $N_n$. The proof below never uses such a law. The boundary enters only through Lemma \ref{lem:R}, for a single copy.
```{=latex}
\end{remark}
```

# Proof of Theorem \ref{thm:main}: the easy directions {#sec.easy}

(iii) implies (i) trivially. Assume (i) for the Dirichlet problem, for some $n$. The function $W_n-N_n$ is nonnegative. The bottom eigenvalue of $M^{\times n}$ is positive, since otherwise $N_n(0)\ge1>0=W_n(0)$. So $W_n-N_n>0$ on an interval $(0,\varepsilon)$, and for every $t>0$
$$0<t\int_0^\infty e^{-t\Lambda}\big(W_n(\Lambda)-N_n(\Lambda)\big)\,d\Lambda=c(t)^n-\Theta(t)^n .$$
Taking $n$-th roots gives (ii). For Neumann, $N_n-W_n\ge0$, and $N_n\ge1>W_n$ for small $\Lambda>0$, so $\Theta(t)^n-c(t)^n>0$ in the same way.

It remains to prove that (ii) implies (iii). From now on $n\ge2$, $m=n-1\ge n/2$, and $y=\sqrt{n/\Lambda}$. The letter $C$ denotes a constant depending only on $M$, which may change from line to line; numbered constants are fixed. We often use $\Gamma(z+x)\le(z+x)^x\,\Gamma(z)$ for $z\ge1$, $x\ge0$.

# Proof of Theorem \ref{thm:main}: Dirichlet {#sec.dirichlet}

Assume (ii). Then $M$ has no closed component, since such a component would give $\Theta\ge1$ while $c(t)\to0$. So the first eigenvalue satisfies $\lambda_1>0$.

**Step 1: a majorant.** Fix $k\in(0,A/4)$ and let $v=(Vw_d-kw_{d-1})_+$, the positive part of the density. With $a=k\sqrt{4\pi}\,\Gamma(p)/(V\,\Gamma(h))$,
$$v=Vw_d\,(1-a\tau^{-1/2})_+\le Vw_d\,e^{-a\tau^{-1/2}} .$$
Since taking the positive part only increases the measure, $R_1(v;u)\ge VL_{1,d}u^{p+1}-kL_{1,d-1}u^{h+1}$. By Lemma \ref{lem:R} there is $u_0$ with $R_1(\mu;u)\le R_1(v;u)$ for $u\ge u_0$. Let $K=R_1(\mu;u_0)/\lambda_1$ and $s=v+K\delta_0$. For $\lambda_1\le u\le u_0$ we have $R_1(\mu;u)\le R_1(\mu;u_0)\le Ku$, and $R_1(\mu;u)=0$ for $u\le\lambda_1$. So $R_1(\mu;u)\le R_1(s;u)$ for all $u\ge0$, and by Lemma \ref{lem:comp}, $R_g(\mu^{*m};\Lambda)\le R_g(s^{*m};\Lambda)$ for all $g\ge1$.

**Step 2: exponential gain.** On the set $\sum_{i=1}^m\tau_i\le\Lambda$, convexity gives $\sum\tau_i^{-1/2}\ge m^{3/2}\Lambda^{-1/2}$. Hence $R_g(v^{*m};\Lambda)\le e^{-am^{3/2}\Lambda^{-1/2}}V^mL_{g,md}\Lambda^{g+mp}$. Expand $s^{*m}$ binomially, with $j$ factors equal to $K\delta_0$. We compare the $j$-th term with the classical value $V^mL_{g,md}\Lambda^{g+mp}$. The change of the constant costs at most $(4\pi)^{jp}(g+1+mp)^{jp}\Lambda^{-jp}V^{-j}\le C^jy^{jd}$. Since $(m-j)^{3/2}\ge m^{3/2}-\frac32jm^{1/2}$, the exponent changes by at most $2ajy$. For $y\le1$ the $j$-th term is at most $\frac1{j!}(C_1ny^d)^j$ times $e^{-am^{3/2}\Lambda^{-1/2}}$ times the classical value. With $a_1=2^{-3/2}a$ and $m\ge n/2$, summing over $j$ gives
$$R_g(\mu^{*m};\Lambda)\le e^{-a_1ny+C_1ny^d}\,V^mL_{g,md}\Lambda^{g+mp}\le e^{-a_1ny/2}\,V^mL_{g,md}\Lambda^{g+mp}\qquad(y\le y_1),\tag{5}$$
where $y_1\le1$ satisfies $C_1y_1^{d-1}\le a_1/2$. The constants can be chosen uniformly for $g$ in a fixed finite set.

**Step 3: from Riesz means to counts.** By (2), $N_1(E)\le VL_{0,d}E^p+C(E^h+1)$ for $E\ge0$. Integrating $N_1(\Lambda-\tau)$ against $\mu^{*m}$ gives
$$N_n(\Lambda)\le VL_{0,d}R_p(\mu^{*m};\Lambda)+C\,R_h(\mu^{*m};\Lambda)+C\,N_m(\Lambda).$$
By (5) with $g=p\ge1$ and the identity $L_{0,d}L_{p,md}=L_{0,nd}$, the first term is at most $e^{-a_1ny/2}W_n(\Lambda)$. We show that the other two are at most $CyW_n(\Lambda)$. Put $D=\Lambda/n=y^{-2}\ge1$.

For $N_m$, use $1_{E\ge0}\le(E+D)_+/D$, so that $N_m(\Lambda)\le D^{-1}R_1(\mu^{*m};\Lambda+D)$. Now (5) with $g=1$ applies at the energy $\Lambda+D=(1+\frac1n)\Lambda$, whose value of $y$ is smaller. Since $(1+\frac1n)^{1+mp}\le e^p$ and $\Gamma(np+1)/\Gamma(mp+2)\le Cn^{p-1}$,
$$R_1(\mu^{*m};\Lambda+D)\le Cn^{p-1}\Lambda^{1-p}\,W_n(\Lambda)=CD^{1-p}\,W_n(\Lambda).\tag{6}$$
So $N_m(\Lambda)\le CD^{-p}W_n(\Lambda)=Cy^dW_n(\Lambda)$.

For $R_h$ with $d\ge3$ we have $h\ge1$, and (5) with $g=h$ gives $R_h(\mu^{*m};\Lambda)\le C\frac{\Gamma(np+1)}{\Gamma(np+1/2)}\Lambda^{-1/2}W_n(\Lambda)\le CyW_n(\Lambda)$. For $d=2$ we have $h=\frac12$, and $E_+^{1/2}\le(E+D)_+/(2\sqrt D)$ with (6) gives $R_{1/2}(\mu^{*m};\Lambda)\le CD^{-1/2}W_n(\Lambda)=CyW_n(\Lambda)$.

**Step 4: high energy.** We have shown $N_n(\Lambda)/W_n(\Lambda)\le e^{-a_1ny/2}+C_2y$ for $y\le y_1$. Let $y_0\le y_1$ with $C_2y_0\le\frac14$, and let $y\le y_0$. If $a_1ny/2\ge1$, the ratio is at most $e^{-1}+\frac14<1$. If $a_1ny/2<1$, then $e^{-x}\le1-\frac x2$ on $[0,1]$ bounds the ratio by $1-\frac14a_1ny+C_2y$, which is below $1$ as soon as $n>4C_2/a_1$. This covers all $\Lambda\ge Bn$ with $B=y_0^{-2}$.

**Step 5: low energy.** Let $0<\Lambda\le Bn$ and choose $t=np/\Lambda\ge t_1:=p/B$. Then $N_n(\Lambda)\le e^{t\Lambda}\Theta(t)^n$, while
$$\frac{e^{t\Lambda}c(t)^n}{W_n(\Lambda)}=e^{np}(np)^{-np}\,\Gamma(np+1)\le e\sqrt{np}.$$
So $N_n/W_n\le e\sqrt{np}\,q^n$ with $q=\sup_{t\ge t_1}\Theta(t)/c(t)$. The quotient $\Theta/c$ is continuous, is below $1$ by (ii), and tends to $0$ at infinity because $\lambda_1>0$. So $q<1$, and $N_n<W_n$ for large $n$. At $\Lambda=0$ both sides vanish. This proves (iii). $\square$

# Proof of Theorem \ref{thm:main}: Neumann {#sec.neumann}

Assume (ii) for the Neumann problem. In this section $N_n(\Lambda)$ counts eigenvalues *strictly below* $\Lambda$. This is the stronger statement for $\Lambda>0$, and at $\Lambda=0$ the count of eigenvalues at most $0$ is at least $1>W_n(0)$. Riesz means of positive order do not see the difference.

**Step 1: a minorant.** Fix $k\in(0,A/4)$. By Lemma \ref{lem:R} there is $\tau_0>0$ with $R_1(\mu;u)\ge VL_{1,d}u^{p+1}+kL_{1,d-1}u^{h+1}$ for $u\ge\tau_0$. Let $s=1_{\{\tau\ge\tau_0\}}(Vw_d+kw_{d-1})$. Then $R_1(\mu;u)\ge R_1(s;u)$ for all $u\ge0$, and Lemma \ref{lem:comp} gives $R_g(\mu^{*m};\Lambda)\ge R_g(s^{*m};\Lambda)$ for $g\ge1$.

**Step 2: exponential gain.** Fix $g=p$ (or let $g$ range over a fixed finite set). For $\tau\ge\tau_0$ the density of $s$ is $Vw_d(\tau)(1+a\tau^{-1/2})$, with $a$ as before. The function $x\mapsto\log(1+ax^{-1/2})$ is decreasing, and convex because its derivative $-\frac a2(x^{3/2}+ax)^{-1}$ is increasing. So on $\sum\tau_i\le\Lambda$ the product of the factors $1+a\tau_i^{-1/2}$ is at least $(1+a\sqrt{m/\Lambda})^m$. Substitute $\tau_i=\tau_0+s_i$. Since $p\ge1$ we have $w_d(\tau_0+s_i)\ge w_d(s_i)$, and the remaining integral is at least $V^mL_{g,md}(\Lambda-m\tau_0)^{g+mp}$. If $m\tau_0/\Lambda\le\frac12$, then $(1-m\tau_0/\Lambda)^{g+mp}\ge e^{-Cny^2}$. With $\log(1+z)\ge z-\frac{z^2}2$ we get, for some $a_1>0$ and $y_1\in(0,1]$,
$$R_g(\mu^{*m};\Lambda)\ge e^{a_1ny}\,V^mL_{g,md}\Lambda^{g+mp}\qquad(y\le y_1).\tag{7}$$

**Step 3: from Riesz means to counts.** By (2), $N_1(E)\ge VL_{0,d}E^p-C(E^h+1)$ for $E>0$. Let $D=\Lambda/n=y^{-2}\ge1$. Splitting at $E=D$ gives $E^h\le D^{-1/2}E^p+D^h$ for $E\ge0$, and $1_{E\ge0}\le D^{-p}(E+D)_+^p$. Hence
$$N_n(\Lambda)\ge VL_{0,d}R_p(\mu^{*m};\Lambda)-CD^{-1/2}R_p(\mu^{*m};\Lambda+D).$$
We need that the shift by $D$ costs only a constant factor. There is $\kappa\ge1$ with $u\,\mu([0,u])\le\kappa R_1(\mu;u)$ for all $u>0$. Near $0$ only the eigenvalue $0$ contributes and both sides are equal for $\kappa=1$. Near infinity this is the Weyl law. In between both sides are bounded and $R_1(\mu;u)\ge u$. Integrating the logarithmic derivative of $R_1$ gives $R_1(\mu;\ell u)\le\ell^\kappa R_1(\mu;u)$ for $\ell\ge1$. Let $\mu_\ell$ be the image of $\mu$ under $\tau\mapsto\tau/\ell$. Then $R_1(\mu_\ell;u)=\ell^{-1}R_1(\mu;\ell u)\le\ell^{\kappa-1}R_1(\mu;u)$. Lemma \ref{lem:comp} yields
$$R_p(\mu^{*m};\ell\Lambda)=\ell^p\,R_p(\mu_\ell^{*m};\Lambda)\le\ell^{\,p+m(\kappa-1)}R_p(\mu^{*m};\Lambda).$$
For $\ell=1+\frac1n$ the factor is at most $e^{p+\kappa-1}$. Therefore, by (7) with $g=p$,
$$N_n(\Lambda)\ge VL_{0,d}R_p(\mu^{*m};\Lambda)(1-C_3y)\ge e^{a_1ny}(1-C_3y)\,W_n(\Lambda)$$
whenever $C_3y\le\frac12$. Since $1-x\ge e^{-2x}$ on $[0,\frac12]$, the right side exceeds $W_n(\Lambda)$ once $n>2C_3/a_1$. This covers all $\Lambda\ge Bn$ for a suitable $B$.

**Step 4: intermediate energy.** Fix $x_0>0$, to be chosen in Step 5, and let $x=\Lambda/n\in[x_0,B]$. Put $\delta=n^{-1/4}$ with $n$ so large that $3\delta\le x_0/2$. For $t>0$ let $P_t$ be the probability measure $\Theta(t)^{-1}e^{-t\tau}d\mu(\tau)$. Its mean decreases continuously from $\infty$ to $0$ as $t$ goes from $0$ to $\infty$. Choose $t$ so that the mean is $x-2\delta$. Then $t$ lies in a compact interval $[t_-,t_+]\subset(0,\infty)$ that depends only on $x_0$ and $B$, and the variance of $P_t$ is at most some $\beta$ there. Let $S$ be the sum of $n$ independent samples. By Chebyshev, $n(x-3\delta)<S<n(x-\delta)$ with probability at least $1-\beta n^{-1/2}$. All such $S$ are strictly below $\Lambda$, so
$$N_n(\Lambda)\ge\Theta(t)^n\,e^{tn(x-3\delta)}(1-\beta n^{-1/2}).$$
On the other hand $W_n(\Lambda)\le e^{tnx}c(t)^n$. With $r=\min_{[t_-,t_+]}\Theta/c>1$, the ratio $N_n/W_n$ is at least $\frac12r^ne^{-3t_+n^{3/4}}$ for large $n$, and this tends to infinity.

**Step 5: low energy.** By $\Gamma(np+1)\ge(np/e)^{np}$, for $0<\Lambda\le x_0n$ we have $W_n(\Lambda)\le\big[V(ex_0/(4\pi p))^p\big]^n$. Choose $x_0$ so small that the bracket is below $1$. Then $W_n(\Lambda)<1\le N_n(\Lambda)$, since the eigenvalue $0$ is counted. This proves the theorem. $\square$

# Two curvature conditions {#sec.curv}

*Proof of Corollary \ref{cor:ch}.* This is the comparison theorem of Debiard, Gaveau and Mazet [DGM76]; here is the argument in our case. We may assume that $M$ is connected, since condition (ii) adds over components. Fix an interior point $y$ of $M$ and let $r$ be the distance to $y$ in $X$. By the Cartan-Hadamard theorem $r^2$ is smooth on $X$, and by Hessian comparison $\Delta r^2\ge2d$. Let $E(x,t)=(4\pi t)^{-p}e^{-r^2/4t}$. Then
$$\partial_tE-\Delta E=E\Big(\frac{\Delta r^2}{4t}-\frac pt\Big)\ge0 .$$
Let $k$ be the Dirichlet heat kernel of $M$ with pole $y$. Both $k$ and $E$ tend to the point mass at $y$ as $t\to0$, and $E>0=k$ on $\partial M$. The maximum principle, applied to the solutions obtained by averaging over the pole and then removing the average, gives $k\le E$. So $E-k$ is a nonnegative supersolution that is positive at the boundary, and by the strong maximum principle it is positive inside. At $x=y$ this says $k(y,y,t)<(4\pi t)^{-p}$. Integrate over $y$ to get (ii) and apply Theorem \ref{thm:main}. $\square$

*Proof of Corollary \ref{cor:ric}.* Let $k$ be the Neumann heat kernel. By Li and Yau [LY86, Theorem 1.1], for $\mathrm{Ric}\ge0$ and convex boundary, every positive solution $u$ of the heat equation with Neumann condition satisfies $|\nabla u|^2/u^2-\partial_tu/u\le p/t$. Convexity enters as the sign of the term $-\mathrm{II}(\nabla f,\nabla f)$, $f=\log u$, at the boundary. Apply this on the connected component of the pole $y$ to $u=k(\cdot,y,t)$ (the heat kernel vanishes on other components). It gives $\partial_t\big(t^pk(y,y,t)\big)\ge0$ [LY86, compare Corollary 2.1]; integrating over $y$ and summing over components shows that $t^p\Theta_M^N(t)$ is nondecreasing. By (3) its limit at $t=0$ is $(4\pi)^{-p}V$, and it is strictly larger than this limit for small $t>0$ because the total boundary measure satisfies $A>0$. By monotonicity it is strictly larger for all $t>0$. This is (ii). $\square$

The Cheeger-Yau comparison bounds heat kernels from below under a lower Ricci bound, which is the wrong direction for the Dirichlet problem. In fact Theorem \ref{thm:hemi} shows that positive curvature can make every Dirichlet power bad.

![Heat trace divided by its Weyl term on hemispheres. Left: Dirichlet. The curves start at 1, drop because of the boundary, and for $d\ge7$ rise above 1 at intermediate times. Right: Neumann.\label{fig:heat}](figures/fig3_curved_heat_trace_criterion.png){width=90%}

<!-- audio-description
Two panels of curves against time. In the left panel the Dirichlet ratios for dimensions 3 and 6 stay below 1, while those for dimensions 7 and 8 dip below 1 near time zero, cross above 1 (near time 0.16 for dimension 7), peak near time 0.4, and fall again. In the right panel the Neumann ratios for dimensions 2, 3 and 4 start at 1 and increase.
-->

Figure \ref{fig:heat} contrasts the two boundary conditions on round hemispheres: the Dirichlet ratio dips below $1$ at short times in every dimension before rising above $1$ for $d\ge7$ (crossing near $t\approx0.157$ and peaking near $t\approx0.4$ for $d=7$), whereas the Neumann ratio increases monotonically from $1$.

# Dirichlet hemispheres {#sec.hemi}

## The modes {#sec.modes}

Put $b=(d-1)/2$ and $A_d=\Gamma(p+1)/d!$. The Dirichlet eigenvalues of $S^d_+$ are $\lambda_l=l(l+d-1)$ for $l\ge1$, with multiplicity $\binom{l+d-2}{d-1}$, so that $N_1(\lambda_l)=\binom{l+d-1}{d}$; see [BB80, FMS25]. The volume of $S^d_+$ gives
$$W_n(\Lambda)=\frac{A_d^n\Lambda^{np}}{\Gamma(np+1)},\qquad W_1(\Lambda)=\frac{\Lambda^p}{d!},\qquad c(t)=A_dt^{-p}.\tag{8}$$
All energies are integers and $W_n$ is increasing. So a bound $N_n(\Lambda)\le W_n(\Lambda+s)$ for all real $\Lambda$ in a range that starts at an integer follows from the same bound at the integers of that range.

*One copy.* The product $d!\,N_1(\lambda_l)=\prod_{i=0}^{d-1}(l+i)$ can be paired using
$$(l+i)(l+d-1-i)=\lambda_l+i(d-1-i).\tag{9}$$
Hence $d!\,N_1(\lambda_l)\ge\lambda_l^{d/2}$, with equality for $d=2$ and strict inequality for $d\ge3$. For $d\ge3$ the power $n=1$ therefore fails at every distinct eigenvalue [FMS25, Theorem A(2)]. For $d=2$ we get $N_1\le W_1$ everywhere. If $d=2$ and $N_n\le W_n$, then
$$N_{n+1}(\Lambda)\le\int W_n(\Lambda-\tau)\,d\mu(\tau)=\int N_1(\Lambda-r)\,dW_n(r)\le W_{n+1}(\Lambda).$$
So every power is good for $d=2$.

*A shifted bound.* By (9) and the inequality between arithmetic and geometric means, $\prod_{i=0}^{d-1}(l+i)\le(l+b)^d=(\lambda_l+b^2)^{d/2}$. Hence, for all $\Lambda\ge0$,
$$N_1(\Lambda)\le W_1(\Lambda+b^2).\tag{10}$$

## A tail lemma {#sec.tail}

For $j\ge1$ and $g\ge1$ let $I_j=\int_0^1x^j(1-x^2)^g\,dx=\frac12B(\frac{j+1}2,g+1)$ and
$$M_j=\max_{0\le x\le1}x^j(1-x^2)^g=\Big(\frac j{j+2g}\Big)^{j/2}\Big(\frac{2g}{j+2g}\Big)^g .$$

```{=latex}
\begin{lemma}[Tail bound]\label{lem:tail}
```

Let $3\le d\le6$, $g\ge2$, $a,s\ge0$, $P=g+p$ and $c=b^2+a-s\ge0$. Suppose that $b^{d-1}\le\frac1{10}M_{d-2}109^{d-2}$ and
$$109\,\big(b\,I_{d-2}-M_{d-1}\big)\ge\tfrac{11}{10}\,b\,M_{d-2}+Pc\,I_{d-1}.\tag{11}$$
Then for every $\Lambda\ge12000$
$$\int(\Lambda+a-\tau)_+^g\,d\mu(\tau)\le\int_0^{\Lambda+s}(\Lambda+s-\tau)^g\,dW_1(\tau).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.tail
label: PROVED
-->

*Proof of Lemma \ref{lem:tail}.* Put $k=l+b$ and $R^2=\Lambda+b^2+a$, so $R>109$ and $\Lambda+a-\lambda_l=R^2-k^2$. The multiplicity of $\lambda_l$ is $(k-b)\prod_{i=1}^{d-2}(l+i)/(d-1)!$. The last $d-2$ factors are symmetric about $k$, so it is at most $(k-b)k^{d-2}/(d-1)!$. With
$$S_j=\sum_{k\in b+\mathbb Z,\ b<k<R}k^j(R^2-k^2)^g,$$
the left side of the lemma is at most $(S_{d-1}-bS_{d-2})/(d-1)!$.

The function $f_j(k)=k^j(R^2-k^2)^g$ is unimodal on $[0,R]$ and vanishes at both ends. Its integral is $R^{j+1+2g}I_j$ and its maximum is $R^{j+2g}M_j$. For each $t\in(0,\max f_j)$, the superlevel set $\{x\in(0,R):f_j(x)>t\}$ is an interval, whose intersection with the complete translated integer lattice $b+\mathbb Z$ has cardinality differing from its length by at most $1$; integrating in $t$ shows that $\sum_{k\in(b+\mathbb Z)\cap(0,R)}f_j(k)$ differs from the integral by at most $R^{j+2g}M_j$. For $S_{d-1}$ we need only an upper bound, so dropping the nonnegative terms with $0<k\le b$ is safe. For $S_{d-2}$, bounding $(R^2-k^2)^g\le R^{2g}$ on the omitted lattice points $k\in(b+\mathbb Z)\cap(0,b]$ gives at most $R^{2g}\sum_{k\in(b+\mathbb Z)\cap(0,b]}k^{d-2}$. For $d=3,4,5,6$ these sums equal $1$, $\frac52$, $9$, and $\frac{707}{16}$, which are at most $1$, $\frac{27}8$, $16$, and $\frac{3125}{32}$, the respective values of $b^{d-1}$. By hypothesis, $b^{d-1}R^{2g}\le\frac1{10}M_{d-2}R^{d-2+2g}$. Therefore
$$S_{d-1}-bS_{d-2}\le R^{2P}I_{d-1}+R^{2P-1}\big(M_{d-1}-bI_{d-2}\big)+\tfrac{11}{10}bM_{d-2}R^{2P-2}.$$
Substitute $\tau=k^2$, $dW_1=k^{d-1}dk/(d-1)!$. The right side of the lemma equals $(R^2-c)^PI_{d-1}/(d-1)!$, which is at least $(R^{2P}-PcR^{2P-2})I_{d-1}/(d-1)!$ by Bernoulli's inequality. Condition (11) says that the first bound is at most the second at $R=109$. Since the right side of (11) is positive, the same comparison holds for all $R\ge109$. $\square$

Each use of the lemma below reduces to the two numerical conditions with explicit $d,g,a,s$, and the script checks them with rational bounds.

## One-factor Riesz means {#sec.onefactor}

```{=latex}
\begin{proposition}\label{prop:riesz}
```

Let $d\nu(\tau)=dW_1(\tau)$ be the Weyl measure of $S^d_+$. For all $u\ge0$, $R_g(\mu;u)\le R_g(\nu;u)$ holds for $d=3,4,5$ and $g\ge2$, and for $d=6$ and $g\ge33$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.riesz
label: PROVED
-->

*Proof of Proposition \ref{prop:riesz}.* Let $g_0=2$ for $d\le5$ and $g_0=33$ for $d=6$. For $g>g_0$, $(u-\tau)_+^g$ is a positive constant times $\int_0^u(u-r)^{g-g_0-1}(r-\tau)_+^{g_0}\,dr$, so it suffices to treat $g=g_0$. For $u\ge12000$ apply Lemma \ref{lem:tail} with $a=s=0$ and $c=b^2$. For $u\le12000$ both sides are nondecreasing in $u$. The script covers this range by about 21700 consecutive intervals $[u_i,u_{i+1}]$ for each $d$ and checks $R_{g_0}(\mu;u_{i+1})\le R_{g_0}(\nu;u_i)$ on each of them in exact arithmetic. $\square$

```{=latex}
\begin{corollary}[Propagation]\label{cor:prop}
```

Let $3\le d\le6$, with $g_0=2$ for $d\le5$ and $g_0=33$ for $d=6$. If $n$ is a good power and $np\ge g_0$, then every power $\ge n$ is good.

```{=latex}
\end{corollary}
```

<!-- statement
id: cor.prop
label: PROVED
-->

*Proof of Corollary \ref{cor:prop}.* Since $W_n(\Lambda)=C\Lambda^{np}$ with a constant $C$,
$$N_{n+1}(\Lambda)=\int N_n(\Lambda-\tau)\,d\mu(\tau)\le C\,R_{np}(\mu;\Lambda)\le C\,R_{np}(\nu;\Lambda)=W_{n+1}(\Lambda).$$
The condition $np\ge g_0$ persists, so induction applies. $\square$

## Dimension three {#sec.three}

We show that $n=2$ is good. Since $np=3\ge2$, Corollary \ref{cor:prop} then gives all later powers. Here $W_2(\Lambda)=\pi\Lambda^3/384$. For $\Lambda\le6000$ the inequality is checked at every integer. The largest ratio $N_2/W_2$ in this range is below $0.954$ and occurs at $\Lambda=5880$.

For $\Lambda\ge6000$ use (10) for one factor. With $k=l+1$ and $R^2=\Lambda+2$,
$$12N_2(\Lambda)\le\sum_{1\le k<R}k(k-1)(R^2-k^2)^{3/2}.$$
Comparing sums with integrals as in Lemma \ref{lem:tail},
$$\sum k^2(R^2-k^2)^{3/2}\le\frac{\pi R^6}{32}+0.18591\,R^5,\qquad \sum k(R^2-k^2)^{3/2}\ge\frac{R^5}5-0.3248\,R^4,$$
while $12W_2(\Lambda)=\frac\pi{32}(R^2-2)^3\ge\frac\pi{32}(R^6-6R^4)$. It suffices that $(0.2-0.18591)R\ge0.3248+\frac{6\pi}{32}$, which holds for $R\ge65$. Here $R>77$.

![Ratio $N_n/W_n$. Left: on $S^3_+$ one copy exceeds 1 at every eigenvalue, and two copies stay below 1. Right: on $S^7_+$ every power exceeds 1 at $\Lambda=7n$; the curves for $n=2,3$ leave the frame there.\label{fig:heal}](figures/fig2_s3_healing_vs_s7_breakdown.png){width=90%}

<!-- audio-description
The figure has two panels. The left panel is for the three-dimensional hemisphere. The ratio for one copy jumps above one at each eigenvalue, and the ratio for two copies stays below one. The right panel is for the seven-dimensional hemisphere. The ratio goes above one for one, two and three copies.
-->

Figure \ref{fig:heal} contrasts this healing on $S^3_+$ with the breakdown on $S^7_+$, where taking additional powers amplifies the violation at $\Lambda=7n$.

## Dimensions four, five and six {#sec.fourfivesix}

We propagate bounds $N_n(\Lambda)\le W_n(\Lambda+s_n)$. Suppose that such a bound holds for $n-1$ with shift $s_{n-1}$ and all $\Lambda\ge0$. Then
$$N_n(\Lambda)\le\int W_{n-1}\big((\Lambda+s_{n-1}-\tau)_+\big)\,d\mu(\tau).$$
Lemma \ref{lem:tail} with $g=(n-1)p$ and $a=s_{n-1}$ gives the bound with shift $s=s_n$ for $\Lambda\ge12000$, provided that (11) holds. For integers $\Lambda\le12000$ the script computes $N_n(\Lambda)$ exactly, by multiplying integer polynomials, and checks the bound with rational bounds for $\pi$. The start is $s_1=b^2$, from (10). Table \ref{tab:shifts} lists the steps.

| $d$ | $n$ | $s_{n-1}$ | $s_n$ | $c=b^2+s_{n-1}-s_n$ |
|:---:|:---:|:---:|:---:|:---:|
| 4 | 2 | 9/4 | 0 | 9/2 |
| 5 | 3 | 4 | 0 | 8 |
| 6 | 2 | 25/4 | 4 | 17/2 |
| 6 | 3 to 10 | 4 | 4 | 25/4 |
| 6 | 11 | 4 | 0 | 41/4 |

: The steps of the induction.\label{tab:shifts}

For $d=5$ the bound for $n=2$ with $s_2=4$ needs no further computation. Sum (10) over one factor and apply Proposition \ref{prop:riesz} with $g=5/2$ at $u=\Lambda+4$.

The table ends with shift 0 at $n=2$ for $d=4$, at $n=3$ for $d=5$ and at $n=11$ for $d=6$, so these powers are good. In these cases $np$ equals $4$, $15/2$ and $33$, and Corollary \ref{cor:prop} gives all later powers. For $\Lambda<3000$ the largest ratios $N_n/W_n$ are below $0.92$ for $d=4$, $n=2$, below $0.999$ for $d=5$, $n=3$ (at $\Lambda=15$), and below $0.923$ for $d=6$, $n=11$ (at $\Lambda=82$).

The earlier powers fail. For $n=1$ this was shown in Section \ref{sec.modes}. For $d=5$ and $n=2$ take $\Lambda=10$. Then $N_2=1$ and $N_2/W_2>1.56$. For $d=6$ and $2\le n\le10$ take $\Lambda=6n+8$. The first two eigenvalues are 6, simple, and 14, with multiplicity 6. So the ground state of energy $6n$ and the $6n$ states with one factor in the second level give $N_n(6n+8)=1+6n$. Table \ref{tab:six} gives the ratios.

|$n$|2|3|4|5|6|7|8|9|10|
|:-|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
|$N_n/W_n>$|2.10|2.19|2.15|2.02|1.85|1.65|1.44|1.24|1.06|

: Lower bounds for $N_n/W_n$ at $\Lambda=6n+8$ in dimension 6.\label{tab:six}

## Dimension seven and above {#sec.seven}

The ground state of the $n$-fold power has energy $nd$, so $N_n(nd)\ge1$. With $x=np$, (8) and $x^x<e^x\Gamma(x+1)$ give
$$W_n(nd)=\frac{A_d^n(2x)^x}{\Gamma(x+1)}<\big[A_d(2e)^p\big]^n .\tag{12}$$
The bracket is below $0.865$ for $d=7$ and below $0.521$ for $d=8$, and the step from $d$ to $d+2$ multiplies it by $e/(d+1)<1$. So $W_n(nd)<1\le N_n(nd)$ for every $n\ge1$ and every $d\ge7$. This completes the proof of Theorem \ref{thm:hemi}. $\square$

The same number shows how the heat-trace condition fails. The ground state alone gives $\Theta(1/2)\ge e^{-p}$, and $c(1/2)=A_d2^p$, so $\Theta(1/2)>c(1/2)$ for $d\ge7$. The violation is at an intermediate time. For small $t$ the boundary term keeps $\Theta$ below $c$, as Figure \ref{fig:heat} shows. For $d=6$ the bracket is about $1.34$, and this argument says nothing.

# Neumann hemispheres {#sec.neuhemi}

*Proof of Theorem \ref{thm:hemiN}.* The Neumann eigenvalues of $S^d_+$ are $\lambda_l=l(l+d-1)$ for $l\ge0$, with multiplicity $\binom{l+d-1}{d-1}$. Write $N_n^<(\Lambda)$ for the number of eigenvalues of the $n$-fold power strictly below $\Lambda$. For $l\ge1$ we have $N_1^<(\lambda_l)=\binom{l+d-1}d$, which by (9) is at least $\lambda_l^p/d!=W_1(\lambda_l)$. On $(\lambda_{l-1},\lambda_l]$ the count $N_1^<$ is constant and $W_1$ is increasing. So $N_1^<(\Lambda)\ge W_1(\Lambda)$ for all $\Lambda>0$, and the inequality is strict when $\Lambda$ is not an eigenvalue.

Now let $n\ge2$ and assume $N_{n-1}^<\ge W_{n-1}$ on $(0,\infty)$. Put $g=(n-1)p\ge1$ and write $W_{n-1}(\Lambda)=C\Lambda^g$. Then
$$N_n^<(\Lambda)\ge C\,R_g(\mu;\Lambda),\qquad R_g(\mu;\Lambda)=g\int_0^\Lambda(\Lambda-r)^{g-1}N_1^<(r)\,dr>R_g(\nu;\Lambda),$$
where $\nu$ is the Weyl measure, and $C\,R_g(\nu;\Lambda)=W_n(\Lambda)$. $\square$

In particular the Neumann heat-trace condition holds on $S^d_+$ for every $d\ge2$. The boundary is totally geodesic and the Ricci curvature is positive, so this agrees with Corollary \ref{cor:ric}.

# No descent to one copy {#sec.descent}

One may ask whether good large powers force the single copy to be good. The hemisphere $S^3_+$ shows that heat-trace and Riesz information does not suffice.

```{=latex}
\begin{proposition}\label{prop:descent}
```

The Dirichlet spectrum of $S^3_+$ has the following properties. The sharp Riesz mean bound $R_g(\mu;u)\le R_g(\nu;u)$ holds for all $g\ge1$ and $u\ge0$. The heat trace satisfies $\Theta(t)<c(t)$ for all $t>0$. Every power $n\ge2$ is good. The power $n=1$ fails at every eigenvalue.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.descent
label: PROVED
-->

*Proof of Proposition \ref{prop:descent}.* The Riesz bound for $g=1$ is Theorem 4.2.5 of [BLPS23], and averaging in the order, as in Lemma \ref{lem:comp}, gives $g\ge1$. The heat-trace bound follows from Theorem \ref{thm:main}, because large powers are good. The statements on powers are Theorem \ref{thm:hemi}. For $n=1$, (9) gives $(6N_1(\lambda_l))^2-\lambda_l^3=\lambda_l^2>0$. $\square$

So no argument that uses only these properties of a spectrum can prove Pólya's inequality for a single copy.

# Scope and consequences {#sec.conclusion}

For powers of a fixed compact manifold with boundary, the sharp Pólya inequality for all large powers is decided by one function of one variable. The sign of the curvature matters. Dirichlet domains in Cartan-Hadamard manifolds always have good large powers. Positive curvature can make every Dirichlet power bad, and for round hemispheres this happens exactly from dimension 7 on. The Neumann inequality holds on every hemisphere and for every power.

## Scope {#sec.scope}

Theorem \ref{thm:main} is stated for compact smooth Riemannian manifolds with smooth nonempty boundary, and for the product boundary condition on the powers. The threshold $n_0$ it provides is not explicit. Corollaries \ref{cor:ch} and \ref{cor:ric} need the stated curvature and convexity conditions; the proof of Corollary \ref{cor:ric} uses the full second fundamental form rather than mean convexity alone.

Theorems \ref{thm:hemi} and \ref{thm:hemiN} concern round hemispheres. Scaling extends them to every radius. The proof of Theorem \ref{thm:hemi} for $3\le d\le6$ uses exact computation for finitely many integers $\Lambda\le12000$, together with the written proofs for larger $\Lambda$; the entire Dirichlet hemisphere classification (Theorem \ref{thm:hemi}) is also formally verified in Lean 4 without external hypotheses. For Theorem \ref{thm:main}, Lean proves necessity given the Laplace identity, integrability and the spectral gap or zero mode. It proves sufficiency from the strict heat inequality and estimates for tensor powers established in the text, including Riesz bounds, peeling, and the Neumann doubling and Gibbs estimates. Those tensor-power and PDE estimates, Corollaries \ref{cor:ch} and \ref{cor:ric}, Theorem \ref{thm:hemiN}, and Proposition \ref{prop:descent} are proved in the text. The paper does not prove Pólya's inequality for a single Euclidean domain.

# Code and data {#sec.code}

This archive holds the Lean 4 formalization (`lean/`), the verification scripts (`code/`), their outputs (`results/`), the figures (`figures/`) and a short introduction for a general reader (`intro/`). The Lean 4 project (`lean/CurvedTensorPowerPolya/`, Mathlib v4.36.0) builds with zero `sorry` and zero `native_decide`, uses strictly the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and passes the external kernel verifier `leanchecker`. The theorem `hemisphere_complete_classification` formally proves the complete Dirichlet hemisphere classification for $d=2,3,4,5,6$ and all $d\ge7$ unconditionally. For Theorem \ref{thm:main} (`curved_tensor_power_necessity`, `DirichletManifoldData`, `NeumannManifoldData`), Lean proves necessity given the Laplace identity, integrability and the spectral gap or zero mode. It proves sufficiency from the strict heat inequality and estimates for tensor powers established in the text, including Riesz bounds, peeling, and the Neumann doubling and Gibbs estimates.

The script `code/verify_hemisphere_classification.py` provides an independent exact Python certificate for the computational part of Theorem \ref{thm:hemi}. It uses only the Python standard library and decides every inequality with integers and fractions, running in about 11 seconds. The script `code/verify_boundary_scan.py` runs an independent boundary-hypothesis and finite-range scan (`results/boundary_scan.txt`), and `code/verify_heat_and_regimes.py` checks identities and samples heat-trace ratios (not part of any proof). The command `make check` runs the Python checks, and `make lean` builds the Lean 4 project. The code and data are archived at https://github.com/mik-tf/curved-tensor-power-polya (DOI: 10.5281/zenodo.25672384).

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), Grok (xAI) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[AL78]** M. Aizenman, E. H. Lieb, *On semi-classical bounds for eigenvalues of Schrödinger operators*, Phys. Lett. A **66** (1978), no. 6, 427-429, doi:10.1016/0375-9601(78)90385-7.
- **[BB80]** P. Bérard, G. Besson, *Spectres et groupes cristallographiques. II: domaines sphériques*, Ann. Inst. Fourier **30** (1980), no. 3, 237-248, doi:10.5802/aif.800.
- **[BLPS23]** D. Buoso, P. Luzzini, L. Provenzano, J. Stubbe, *Semiclassical estimates for eigenvalue means of Laplacians on spheres*, J. Geom. Anal. **33** (2023), no. 9, article 280, doi:10.1007/s12220-023-01326-6, arXiv:2205.14537.
- **[DGM76]** A. Debiard, B. Gaveau, E. Mazet, *Théorèmes de comparaison en géométrie riemannienne*, Publ. Res. Inst. Math. Sci. **12** (1976), no. 2, 391-425, doi:10.2977/prims/1195190722.
- **[FL25]** R. L. Frank, S. Larson, *Riesz means asymptotics for Dirichlet and Neumann Laplacians on Lipschitz domains*, Invent. Math. **241** (2025), no. 3, 999-1079, doi:10.1007/s00222-025-01352-x, arXiv:2407.11808.
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for higher-dimensional Neumann balls*, arXiv:2607.29305 (2026).
- **[FMS25]** P. Freitas, J. Mao, I. Salavessa, *Pólya-type inequalities on spheres and hemispheres*, Ann. Inst. Fourier **75** (2025), no. 3, 979-1051, doi:10.5802/aif.3657, arXiv:2204.07277.
- **[FW25]** P. Freitas, R. Wang, *Pólya's conjecture on $\mathbb S^1\times\mathbb R$*, arXiv:2506.04341 (2025).
- **[HW26]** X. He, Z. Wang, *Pólya's conjecture for thin products*, Int. Math. Res. Not. IMRN **2026**, no. 16, rnag182, doi:10.1093/imrn/rnag182, arXiv:2402.12093.
- **[Ivr80]** V. Ya. Ivrii, *Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary*, Funct. Anal. Appl. **14** (1980), no. 2, 98-106, doi:10.1007/BF01086550.
- **[Ivr16]** V. Ivrii, *100 years of Weyl's law*, Bull. Math. Sci. **6** (2016), no. 3, 379-452, doi:10.1007/s13373-016-0089-y, arXiv:1608.03963.
- **[Kel66]** R. Kellner, *On a theorem of Pólya*, Amer. Math. Monthly **73** (1966), no. 8, 856-858, doi:10.2307/2314181.
- **[Lap97]** A. Laptev, *Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces*, J. Funct. Anal. **151** (1997), no. 2, 531-545, doi:10.1006/jfan.1997.3155.
- **[LY86]** P. Li, S.-T. Yau, *On the parabolic kernel of the Schrödinger operator*, Acta Math. **156** (1986), 153-201, doi:10.1007/BF02399203.
- **[Per26a]** M. Perreault, *Unconditional Dirichlet tensor-power Pólya inequalities and the asymptotic spectrum of spectral measures*, research paper, version 1.0 (2026), https://github.com/mik-tf/dirichlet-tensor-power-polya, doi:10.5281/zenodo.25662507.
- **[Per26b]** M. Perreault, *Unconditional Neumann tensor-power Pólya inequalities for smooth domains*, research paper, version 1.0.1 (2026), https://github.com/mik-tf/neumann-tensor-power-polya, doi:10.5281/zenodo.25666576.
- **[Pha81]** Pham The Lai, *Meilleures estimations asymptotiques des restes de la fonction spectrale et des valeurs propres relatifs au laplacien*, Math. Scand. **48** (1981), 5-38, doi:10.7146/math.scand.a-11895.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
- **[See78]** R. Seeley, *A sharp asymptotic remainder estimate for the eigenvalues of the Laplacian in a domain of $\mathbb R^3$*, Adv. Math. **29** (1978), no. 2, 244-269, doi:10.1016/0001-8708(78)90013-0.
- **[See80]** R. Seeley, *An estimate near the boundary for the spectral function of the Laplace operator*, Amer. J. Math. **102** (1980), no. 5, 869-902, doi:10.2307/2374196.
