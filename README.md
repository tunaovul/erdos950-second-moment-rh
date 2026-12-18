# The de Bruijn–Erdős–Turán second moment (Erdős Problem #950) under the Riemann hypothesis

**Status.** This is an AI-assisted argument. One independent AI review checked it. No human
expert has checked it, and it is not peer reviewed.

**Lean.** The main step, from the mean-square bound (SV) of Section 2 to the two asymptotics
$\sum_{n< x} f(n) \sim x$ and $\sum_{n< x} f(n)^2 \sim x$, has a Lean 4 proof:
[erdos950-moments-lean](https://github.com/tunaovul/erdos950-moments-lean). There (SV) is an
explicit hypothesis. Its derivation from RH and the error terms in the theorem below are not
formalized.

## Summary

For $n \ge 1$ let

$$f(n) = \sum_{p< n} \frac{1}{n-p},$$

where $p$ runs over primes. De Bruijn, Erdős and Turán stated, without proof, that
$\sum_{n< x} f(n) \sim \sum_{n< x} f(n)^2 \sim x$ ([Er77c, p. 63]). The first asymptotic follows
from the prime number theorem. The second is the statement
`Erdos950.erdos_950.variants.debruijn_erdos_turan` in google-deepmind/formal-conjectures
(together with the first). Tao remarked on the erdosproblems.com forum that it seems to require
the prime number theorem in almost all short intervals $[x, x + x^\theta]$ for $\theta$ close to
$0$, which is known on the density hypothesis or RH. This note writes out that deduction from RH.

**Theorem.**
1. (Unconditional.) $\displaystyle\sum_{n< x} f(n) = x + O\!\left(\frac{x}{\log x}\right)$.
2. (Assuming RH.) $\displaystyle\sum_{n< x} \bigl(f(n)-1\bigr)^2 \ll \frac{x\,(\log\log x)^2}{\log x}$.
3. (Assuming RH.) Hence $\displaystyle\sum_{n< x} f(n)^2 = x + O\!\left(\frac{x(\log\log x)^2}{\log x}\right)$,
   so $\sum_{n< x} f(n)^2 \sim x$. Also $\#\{n< x : |f(n)-1|>\varepsilon\} \le \varepsilon^{-2}\sum_{n< x}(f(n)-1)^2 = o(x)$
   for every $\varepsilon>0$, so $f(n)\to 1$ along a set of density $1$.

Here $x$ is a positive integer and $n$ runs over $0 \le n < x$ (with $f(0)=f(1)=f(2)=0$), which
matches the `Finset.range x` sums in the formal statement. The three questions of #950 itself
($\liminf f = 1$, $\limsup f = \infty$, $f(n) = o(\log\log n)$) are not touched.

**On RH.** Levent Alpöge announced in November 2026 a proof of the Riemann hypothesis, found with
Claude and formalized in Lean 4 (see W. D. Banks, arXiv:2612.09198; also arXiv:2612.00887 and
arXiv:2612.08225, the latter describing a distributed human audit). formal-conjectures marked RH
as solved in PR #8111 (merged 2026-11-24). If that proof stands, Parts 2 and 3 are unconditional.
We still state them under RH, because the deduction here is independent of how RH is proved, and
because formal-conjectures asks for a formal proof of the moment statement itself before calling
it solved.

## 1. Notation

$p$ always denotes a prime. $\theta(x) = \sum_{p\le x}\log p$ and $\psi(x) = \sum_{m \le x}\Lambda(m)$.
For $n \ge 3$ and $0 \le k \le n-1$ let

$$P_n(k) = \#\{p : n-k \le p \le n-1\}, \qquad \Theta_n(k) = \sum_{n-k\le p\le n-1}\log p = \theta(n-1)-\theta(n-1-k),$$

so $P_n(0)=0$ and $P_n(n-1)=\pi(n-1)$. For a dyadic block we fix $N$, write $L = \log N$, and use
the norm $\|a\| = \bigl(\sum_{N< n\le 2N} a_n^2\bigr)^{1/2}$ on sequences indexed by
$n\in(N,2N]$. Implied constants are absolute unless stated otherwise.

## 2. The analytic input

**Saffari–Vaughan.** Assuming RH,

$$\int_1^X \bigl(\psi(x+h)-\psi(x)-h\bigr)^2\,dx \ \ll\ hX\Bigl(\log\frac{2X}{h}\Bigr)^2 \qquad (0< h\le X). \qquad \text{(SV)}$$

This is quoted as equation (3) in T. H. Chan, arXiv:math/0206292, attributed to B. Saffari and
R. C. Vaughan, *On the fractional parts of $x/n$ and related sequences. II*, Ann. Inst. Fourier
27 (1977), 1–30. O. Gorodetsky (arXiv:2111.00853, Math. Z. 308 (2024)) quotes the same bound as
Saffari–Vaughan Lemma 7, in the form
$\frac1X\int_0^X\bigl(\sum_{x< n\le x+H}\Lambda(n)-H\bigr)^2dx \ll H(1+\log(X/H))^2$ for $1\le H\le X$.

**Selberg.** Assuming RH,

$$J(x,\delta) := \int_1^x \bigl|\theta(y+\delta y)-\theta(y)-\delta y\bigr|^2\,dy \ \ll\ \delta x^2\log^2 x \qquad (1/x \le \delta \le 1). \qquad \text{(S)}$$

This is quoted as equation (1) in M. Cully-Hugill and A. W. Dudek, *An explicit mean-value
estimate for the PNT in intervals*, arXiv:2206.00433, from A. Selberg, *On the normal density of
primes in small intervals, and the difference between consecutive primes*, Arch. Math. Naturvid.
47 (1943), 87–105, second display on p. 172. Their Theorem 1 is an explicit version: assuming RH,
$J(x,\delta) < 202\,\delta x^2\log^2 x$ for all $x\ge 10^8$ and $0< \delta\le 10^{-8}$.

What the proof uses is the following consequence.

**Lemma 1 (RH).** There are constants $c_1\in(0,1/2]$ and $N_0$ such that for $N\ge N_0$ and
integers $1\le k\le c_1N$,

$$\sum_{N< n\le 2N}\bigl(\Theta_n(k)-k\bigr)^2 \ \ll\ kN\log^2 N.$$

*Proof from (SV), with $c_1 = 1/2$.* For $x\in[n-1,n)$ and integer $k$, $\theta(x)-\theta(x-k) =
\theta(n-1)-\theta(n-1-k) = \Theta_n(k)$, because $\theta$ is constant on $[m, m+1)$. Hence

$$\sum_{N< n\le 2N}\bigl(\Theta_n(k)-k\bigr)^2 = \int_N^{2N}\bigl(\theta(x)-\theta(x-k)-k\bigr)^2dx.$$

The same identity holds with $\psi$. Substituting $y = x-k$ and using (SV) with $X = 2N$,

$$\int_N^{2N}\bigl(\psi(x)-\psi(x-k)-k\bigr)^2dx \le \int_1^{2N}\bigl(\psi(y+k)-\psi(y)-k\bigr)^2dy \ll kN\log^2(4N/k) \ll kNL^2.$$

It remains to pass from $\psi$ to $\theta$. Let $R(x) = [\psi(x)-\psi(x-k)]-[\theta(x)-\theta(x-k)]$,
the sum of $\log p$ over prime powers $p^j$, $j\ge2$, in $(x-k,x]$. For $x\in[N,2N]$ this interval
lies in $[N/2, 2N]$ and has length $k\le N$. It contains at most $k/\sqrt{2N}+1$ squares and, for
each of the $O(L)$ exponents $j\ge3$, at most $k/(N/2)^{2/3}+1$ $j$-th powers. So
$0 \le R(x) \ll L(k/\sqrt N + L)$. Also
$\int_N^{2N}R(x)\,dx \le k\,(\psi(2N)-\theta(2N)) \ll k\sqrt N$, because each prime power is
counted for $x$ in a set of measure at most $k$. Therefore

$$\int_N^{2N}R(x)^2dx \le \sup R\cdot\int_N^{2N} R \ll L\Bigl(\frac{k}{\sqrt N}+L\Bigr)k\sqrt N = k^2L + kL^2\sqrt N \ll kNL^2,$$

and Minkowski's inequality in $L^2[N,2N]$ gives the lemma. $\square$

Appendix A derives Lemma 1 from (S) instead (with $c_1 = 1/6$, or $c_1 = 10^{-8}/6$ and explicit
constants from the Cully-Hugill–Dudek theorem). It works with $\theta$ directly, so no
prime-power step is needed. Either source suffices.

**Comparison with the sketch.** The sketch in our notes cited the input as
$\int_X^{2X}(\psi(x)-\psi(x-h)-h)^2dx \ll hX\log^2X$ for $1\le h\le X$. (SV) implies this after the
shift $y = x-h$, with the sharper factor $\log^2(2X/h)$. So the cited form was right, and the
proof needs no change. Only the exponent $2$ on the logarithm matters (Step 3 below). A factor
$\log^A$ with $A>2$ would not be enough.

## 3. Proof of Part 2

Fix a large $N$ and let $M = \lfloor c_1N\rfloor$ and $K = \lceil L\rceil$, so $K\le M\le N/2$.

**Step 1 (Abel summation).** For $n\ge3$, $\mathbf 1[n-d \text{ prime}] = P_n(d)-P_n(d-1)$, so
summation by parts gives

$$f(n) = \sum_{d=1}^{n-1}\frac{P_n(d)-P_n(d-1)}{d} = \sum_{k=1}^{n-2}\frac{P_n(k)}{k(k+1)} + \frac{\pi(n-1)}{n-1}.$$

The same identity with $P_n(k)$ replaced by $k/L$ gives

$$m(n) := \sum_{k=1}^{n-2}\frac{k/L}{k(k+1)} + \frac{1}{L} = \frac{H_{n-1}}{L} = 1+O(1/L) \qquad (N< n\le 2N),$$

where $H_m$ is the $m$-th harmonic number. Subtracting,

$$f(n)-m(n) = \sum_{k=1}^{n-2}\frac{P_n(k)-k/L}{k(k+1)} + \frac{\pi(n-1)-(n-1)/L}{n-1}.$$

For $k > M$ we have $|P_n(k)-k/L| \le \pi(2N)+2N/L \ll N/L$ and $\sum_{k>M}\frac1{k(k+1)} \le 1/M$,
so these terms contribute $O(1/L)$. The last term is $O(1/L)$ by Chebyshev's bound. Hence, for
every $n\in(N,2N]$,

$$f(n)-1 = \sum_{k=1}^{M}\frac{P_n(k)-k/L}{k(k+1)} + O(1/L). \qquad \text{(1)}$$

**Step 2 (Minkowski).** Taking $\|\cdot\|$ of (1),

$$\|f-1\| \le \sum_{k=1}^{M}\frac{\|P(k)-k/L\|}{k(k+1)} + O\bigl(\sqrt N/L\bigr). \qquad \text{(2)}$$

**Step 3 (large gaps, $K\le k\le M$).** Every prime in $[n-k,n-1]$ satisfies
$N/2\le p<2N$, so $|\log p - L|\le\log 2$ and $|\Theta_n(k)-LP_n(k)|\le(\log2)P_n(k)$. Writing
$P_n(k)\le|P_n(k)-k/L|+k/L$ and rearranging (for $L\ge 2$),

$$\Bigl|P_n(k)-\frac kL\Bigr| \le \frac{2}{L}\bigl|\Theta_n(k)-k\bigr| + \frac{2k}{L^2}.$$

By Lemma 1, $\|P(k)-k/L\| \ll \sqrt{kN} + k\sqrt N/L^2$. Therefore

$$\sum_{K\le k\le M}\frac{\|P(k)-k/L\|}{k(k+1)} \ll \sqrt N\sum_{k\ge K}k^{-3/2} + \frac{\sqrt N}{L^2}\sum_{k\le M}\frac1k \ll \sqrt N\Bigl(K^{-1/2}+\frac1L\Bigr).$$

**Step 4 (small gaps, $k< K$).** Here no information on primes in short intervals is needed.
Since $0\le P_n(k)\le k$,

$$\sum_{N< n\le2N}P_n(k)^2 \le k\sum_{N< n\le2N}P_n(k) = k\sum_{d=1}^{k}\#\{n\in(N,2N] : n-d \text{ prime}\} \le k^2\pi(2N),$$

so $\|P(k)\|\ll k\sqrt{N/L}$, and $\|k/L\| = k\sqrt N/L$. Hence $\|P(k)-k/L\|\ll k\sqrt{N/L}$ and

$$\sum_{k< K}\frac{\|P(k)-k/L\|}{k(k+1)} \ll \sqrt{\frac NL}\sum_{k< K}\frac1{k+1} \ll \sqrt N\,\frac{\log K}{\sqrt L}.$$

(This part includes the "diagonal" contribution of each prime to its own neighbours; it is an
error term, of size about $\sqrt{N/L}$ per fixed $k$.)

**Step 5 (one block).** Combining (2) with Steps 3 and 4,

$$\|f-1\| \ll \sqrt N\Bigl(K^{-1/2}+\frac{\log K}{\sqrt L}+\frac1L\Bigr) \ll \sqrt N\,\frac{\log L}{\sqrt L},$$

that is,

$$\sum_{N< n\le2N}\bigl(f(n)-1\bigr)^2 \ll \frac{N(\log\log N)^2}{\log N} \qquad (N\ge N_0). \qquad \text{(3)}$$

**Step 6 (all $n< x$).** All terms are nonnegative, so we may cover $[0,x)$ by $[0,\sqrt x]$ and the
blocks $(2^j,2^{j+1}]$ with $\sqrt x/2\le 2^j< x$. Pointwise $0\le f(n)\le H_{n-1}\le 1+\log n$, so
$n\le\sqrt x$ contributes $O(\sqrt x\log^2x)$. For the blocks, (3) with $\log 2^j\ge\frac12\log x-1$
gives a total of $\ll \frac{(\log\log x)^2}{\log x}\sum_{2^j< x}2^j \ll \frac{x(\log\log x)^2}{\log x}$.
This proves Part 2. $\square$

## 4. Proof of Part 1 (unconditional)

For an integer $x\ge3$,

$$\sum_{n< x}f(n) = \sum_{p< x}\ \sum_{d=1}^{x-1-p}\frac1d = \sum_{p< x}H_{x-1-p}.$$

Since $H_m = \log(m+1)+O(1)$ for $m\ge0$, this is
$\sum_{p< x}\log(x-p) + O(\pi(x)) = \pi(x)\log x - \sum_{p< x}\log\frac{x}{x-p} + O(\pi(x))$.
The prime number theorem gives $\pi(x)\log x = x+O(x/\log x)$. For the middle sum, primes
$p\le x/2$ contribute at most $\pi(x)\log2$. For $p>x/2$ write $x-p\in[2^i,2^{i+1})$; by the
Brun–Titchmarsh inequality there are $\ll 2^i/(i+1)$ such primes, each with weight
$\le\log(x/2^i)$. The terms with $2^i\le\sqrt x$ give $O(\sqrt x\log x)$, and the rest give
$\ll\frac{x}{\log x}\sum_{j\ge0}(j+1)2^{-j} \ll \frac{x}{\log x}$, where $j = \lfloor\log_2x\rfloor-i$.
Hence $\sum_{n< x}f(n) = x+O(x/\log x)$. $\square$

## 5. Proof of Part 3

Since $n$ runs over $x$ integers,

$$\sum_{n< x}f(n)^2 = \sum_{n< x}\bigl(f(n)-1\bigr)^2 + 2\sum_{n< x}f(n) - x = x + O\Bigl(\frac{x(\log\log x)^2}{\log x}\Bigr)$$

by Parts 1 and 2. This gives both the upper and the lower bound, so no separate lower-bound
argument is needed. $\square$

## 6. Remarks

- **Where RH is used.** Only in Lemma 1, and only for $\log N\le k\le c_1N$. For
  $k\ge N/(\log N)^3$ the prime number theorem with error term $O(x/(\log x)^4)$ already gives
  $|P_n(k)-k/L|\ll k/L^2$ for every $n$, which is as good as Step 3 needs. Under RH,
  $|\theta(x)-x|\ll\sqrt x\log^2x$ does the same for $k\ge\sqrt N(\log N)^3$. So the
  mean-square theorem is really needed only in the range $\log N\le k\le\sqrt N(\log N)^3$.
- **Why something like this is needed.** The Lean theorem in
  williamcao9854-cell/erdos950-short-interval-barrier (from FC issue #9191) proves the converse
  direction: together with the prime number theorem and a sieve upper bound, the second-moment
  asymptotic implies the prime number theorem in almost all intervals of length $N^\theta$, for
  every $\theta\in(0,1)$. So a PNT-only proof cannot work, and the short-interval input above is
  the natural route. That issue recalls that this input is known unconditionally only for
  $\theta>2/15$ (Guth–Maynard).
- **Size of the variance.** The bound in Part 2 is probably off by $(\log\log x)^2$. Numerically
  (Section 7), $\frac{\log x}{x}\sum_{n< x}(f(n)-1)^2$ stays near $1.4$, which suggests order
  $x/\log x$. We do not prove a lower bound.
- **Novelty.** The argument is a standard use of Selberg's and Saffari–Vaughan's mean-square
  bound. An expert would likely see it as routine, and Tao's forum remark already points to it.
  The claim is only that we found no written deduction. The FC review on PR #9374 asked for one,
  and searches on 2026-12-18 (FC issues and PRs, erdosproblems.com, Left to Solve, GitHub code and
  repository search, the arXiv API) found none.

## 7. Numerics

$f(n)$ was computed for $n<10^7$ by FFT convolution of the prime indicator with $1/d$, checked
against direct summation at several $n$.

| $x$ | $\frac1x\sum_{n< x}f(n)$ | $\frac1x\sum_{n< x}f(n)^2$ | $\frac1x\sum_{n< x}(f(n)-1)^2$ | same $\times\log x$ |
|---|---|---|---|---|
| $10^3$ | 1.1079 | 1.3685 | 0.1527 | 1.05 |
| $10^4$ | 1.0905 | 1.3181 | 0.1371 | 1.26 |
| $10^5$ | 1.0700 | 1.2571 | 0.1171 | 1.35 |
| $10^6$ | 1.0556 | 1.2133 | 0.1021 | 1.41 |
| $10^7$ | 1.0461 | 1.1822 | 0.0900 | 1.45 |

Both moments approach $1$ slowly, at a rate of about $c/\log x$, as Parts 1–3 predict. At $10^7$
the second moment is still $18\%$ above $x$, so the numbers are consistent with the theorem but
cannot confirm the limit by themselves. For $n<10^7$, $\max f = 2.63$ and $\min_{n>100}f = 0.60$.

Lemma 1 at $N = 5\cdot10^6$: the ratio $\sum_{N< n\le2N}(\Theta_n(k)-k)^2/(kN\log N)$ equals
$0.96, 0.79, 0.64, 0.47, 0.30, 0.16, 0.05$ for $k = 1, 10, 10^2, \dots, 10^6$. These are far below
the bound $kN\log^2N$ that the proof uses.

## Credits

- N. G. de Bruijn, P. Erdős and P. Turán stated both asymptotics (as reported in [Er77c, p. 63]).
- Terence Tao, erdosproblems.com forum, thread 950 (25 August 2025), identified the input: the
  prime number theorem in almost all short intervals at every scale, available on the density
  hypothesis or RH. This note carries out that route under RH.
- Ofir Gorodetsky's MathOverflow answer (mathoverflow.net/a/508499, question 508491) gave the
  first attempted proof, via prime pairs and the prime number theorem.
- The author of FC issue #9191 (GitHub: williamcao9854-cell) located the gap at short gaps in
  that answer, proved the converse "barrier" theorem in Lean, and suggested an RH-conditional
  variant.
- The FC reviewer of PR #9374 (GitHub: bocowgill) asked for exactly this deduction, including the
  treatment of gaps below the short-interval cutoff. Step 4 is the answer to that question.
- The analytic input is due to A. Selberg (1943) and B. Saffari and R. C. Vaughan (1977). The
  explicit version is by M. Cully-Hugill and A. W. Dudek.
- RH: L. Alpöge (2026); see arXiv:2612.09198.

## Appendix A. Lemma 1 from Selberg's form (S)

Write $\Delta(x,h) = \theta(x+h)-\theta(x)-h$ and $D(y,\delta) = \theta(y+\delta y)-\theta(y)-\delta y$.
Suppose $J(x,\delta)\le C\delta x^2\log^2x$ for $x\ge x_0$ and $\delta\in I$, where $I = [1/x,1]$
from (S), or $I = (0,10^{-8}]$ with $C = 202$ and $x_0 = 10^8$ from Cully-Hugill–Dudek. Let
$\delta_0 = \sup I$.

**Claim.** For $2X\ge x_0$ and $1\le h\le\delta_0X/3$,
$\int_X^{2X}\Delta(x,h)^2dx \le 312\,C\,hX\log^2(3X)$.

*Proof.* For every $z>x+h$ the linear terms cancel in

$$\Delta(x,h) = D\Bigl(x,\frac{z-x}{x}\Bigr) - D\Bigl(x+h,\frac{z-x-h}{x+h}\Bigr).$$

So $\Delta(x,h)^2\le 2A+2B$ for the two squares $A$ and $B$. Average over $z\in[x+2h,x+3h]$ and
integrate over $x\in[X,2X]$.

For $A$, substitute $\delta = (z-x)/x\in[2h/x,3h/x]\subset[h/X,3h/X]$, with $dz = x\,d\delta$.
This gives
$\int_X^{2X}\!\!\int A\,dz\,dx \le 2X\int_{h/X}^{3h/X}J(2X,\delta)\,d\delta \le 48\,C\,h^2X\log^2(2X)$.

For $B$, substitute $w = x+h\in[X,3X]$ and $\delta = (z-w)/w\in[h/(3X),2h/X]$, with
$dz = w\,d\delta$. This gives
$\int_X^{2X}\!\!\int B\,dz\,dx \le 3X\int_{h/(3X)}^{2h/X}J(3X,\delta)\,d\delta \le 108\,C\,h^2X\log^2(3X)$.

Every $\delta$ used lies in $I$: $\delta\ge h/(3X)\ge 1/(3X)$ and $\delta\le 3h/X\le\delta_0$.
Multiplying by $2/h$ and adding gives the claim. $\square$

**Lemma 1 from the claim.** As in Section 2,
$\sum_{N< n\le2N}(\Theta_n(k)-k)^2 = \int_{N-k}^{2N-k}\Delta(y,k)^2dy$. For $k\le N/2$ this
range lies in $[N/2,N]\cup[N,2N]$. Apply the claim with $X = N/2$ and $X = N$; this needs
$k\le\delta_0N/6$. So Lemma 1 holds with $c_1 = \delta_0/6$ and an explicit constant, with no
prime-power step.
