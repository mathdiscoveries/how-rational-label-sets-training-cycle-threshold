# The last threshold for rational soft labels in one-logit training

Let \(N\ge2\) and \(1\le a<N\) be coprime integers. For a real step size \(\eta>0\), set
\[
 q=a/N,\qquad \sigma(z)=(1+e^{-z})^{-1},\qquad
 F_\eta(z)=z+\eta(q-\sigma(z))\quad(z\in\mathbb R).
\]
Write \(F_\eta^j\) for iteration, with integer \(j\ge0\) and zeroth iterate the identity. A cycle of least period \(p\ge1\) consists of the \(p\) distinct successive points starting at a point fixed by \(F_\eta^p\). Its multiplier is the derivative of that iterate there. Convergence to a cycle means that the distance to the finite set tends to zero. Its basin is the set of such initial points. Call the step size \(N\)-locked if a cycle of least period \(N\) has basin of full Lebesgue measure in \(\mathbb R\). Define
\[
 E(a,N)=\inf\{b>0:\text{ every real }\eta>b\text{ is }N\text{-locked}\},
 \qquad \inf\varnothing=+\infty .
\]
All logarithms are natural.

## Theorem

For every such pair, \(0<E(a,N)<\infty\). At every \(\eta>E(a,N)\) there is a cycle of least period \(N\) with multiplier of absolute value strictly below one and basin of full measure. It has exactly \(a\) positive and \(N-a\) negative points. Every other periodic orbit has multiplier of absolute value strictly above one.

For \(N=2\) the threshold is \(8\) and no two-cycle exists at or below it. For every \(N\ge3\), put \(E=E(a,N)\). The step size \(E\) itself is \(N\)-locked with the same sign count. The cycle arises in a nondegenerate saddle-node of \(F_\eta^N\) at \(E\). Precisely, at each point of this cycle, with \(P(z,\eta)=F_\eta^N(z)-z\), one has
\[
 P=P_z=0,\qquad P_{zz}P_\eta<0
 \quad\text{at }\eta=E .
\]
The local attracting branch for \(\eta>E\) is the full-measure cycle above. For some \(0<\delta<E\) depending on \(a,N\), every \(\eta\in(E-\delta,E)\) has **no** cycle of least period \(N\) with multiplier of absolute value at most one, and is not \(N\)-locked.

Uniformly over the allowed numerators as \(N\to\infty\),
\[
 \frac{E(a,N)}{N}-2\log E(a,N)\longrightarrow 2-2\log 2,
 \qquad \frac{E(a,N)}{2N\log N}\longrightarrow 1 .
\]

### Exact characterization and dependence on the numerator

For each \(N\ge3\) and real \(h\ge6\), put \(\eta=Nh\) and define
\[
 t=\operatorname{arcosh}(\eta/4-1),\qquad
 d(x)=\frac{\eta}{1+e^x}\quad(x\in\mathbb R),\qquad
 w=h-2t-d(t),\qquad
 I=\begin{cases}0 & a\in\{1,N-1\},\\1&1<a<N-1.\end{cases}
\]
Here \(\operatorname{arcosh}\) is the nonnegative inverse of hyperbolic cosine. Let \(r\) be the unique integer in \(\{1,\ldots,N-1\}\) with \(ar\equiv1\pmod N\). There is exactly one pair of real numbers \((h,z)\) satisfying
\[
 \begin{gathered}
 h\ge6,\qquad |w|\le .02,\qquad
 z-t,\ -F_\eta^{N-r}(z)-t\ \in[-.25,.45],\\
 F_\eta^N(z)=z,\qquad (F_\eta^N)'(z)=1 .
 \end{gathered}
\]
For this pair \(h>6\), \(E(a,N)=Nh\), and
\[
 \left|2w+d(t+h)-I\,d(t+d(t)+h)\right|\le160 e^{-2h}.
\]
For every \(N\ge3\), \(E(1,N)=E(N-1,N)\), and for every integer \(1<a<N-1\) coprime to \(N\),
\[
 E(1,N)<E(a,N).
\]
The strict comparison is vacuous when there are no such integers.
Moreover, uniformly over these interior numerators as \(N\to\infty\),
\[
 N(\log N)^2\big(E(a,N)-E(1,N)\big)\longrightarrow e^{-4}.
\]
Here uniformity means that for each real tolerance \(\tau>0\) there is an integer \(N_0\) depending only on \(\tau\) such that the absolute error is below \(\tau\) for every \(N\ge N_0\) and every admissible interior numerator.

### Complete ordering at each denominator

Fix any integer \(N\ge3\). Reflection gives \(E(a,N)=E(N-a,N)\).
From each pair \(\{a,N-a\}\) of reduced numerators use the unique representative with \(r<N/2\). For this representative set
\[
 \theta(a)=r/N,\qquad m(a)=\min(a,N-a).
\]
Take any two such representatives \(a,a'\) with \(\theta(a)<\theta(a')\). Let \(p/M\) be the unique reduced fraction of smallest positive denominator strictly between \(\theta(a)\) and \(\theta(a')\), with integers \(M\ge3\) and \(0<2p<M\). Use \([A]=1\) for a true condition \(A\), and \(0\) otherwise. Put
\[
 J=\min\{M-1,m(a),m(a')\},\quad
 K=(M-2p)[J=M-1],\quad
 L=[J=m(a)]-[J=m(a')],\quad \kappa=4K+L .
\]
All ties in the minimum contribute. Then
\[
 \kappa\ne0,\qquad
 \operatorname{sgn}(E(a',N)-E(a,N))=\operatorname{sgn}\kappa .
\]
Here \(\operatorname{sgn}\) is the usual sign function. In increasing order of \(\theta\), a pair has decreasing thresholds exactly when
\(m(a')<\min\{M-1,m(a)\}\), in which case \(a'=N-m(a')\).
At fixed \(N\), the only equal thresholds are for identical or reflected numerators. There are \(\varphi(N)/2\) distinct values, where \(\varphi(N)\) counts the reduced numerators. Pairwise statements are vacuous for a single representative.

More precisely, set \(h=E(a,N)/N\), evaluate \(t,d\) there and put
\[
 d_0=d(t),\quad B=Nh e^{-t},\quad A=B e^{-d_0},\quad W=1-d_0/h.
\]
As \(N\to\infty\), uniformly over all ordered pairs above,
\[
 \frac{2W e^{Jh}}{N}\big(E(a',N)-E(a,N)\big)
 = A(2BK+L)+O((J+1)e^{-h})
 = 2e^{-2}\kappa+o(1).
\]
The big-O constant is absolute, and the little-oh error tends to zero in absolute value uniformly, even for growing \(J\). In particular the gap is asymptotic to \(\kappa e^{-2}N e^{-Jh}\) in the sense of a ratio tending to one uniformly.

Call the representatives with \(m(a)\ge3\) and \(\theta(a)<1/3\) the lower side, and those with \(m(a)\ge3\) and \(\theta(a)>1/3\) the upper side. For \(a\) on the lower side and \(a'\) on the upper side, \(E(a,N)<E(a',N)\) and
\[
 N^3(\log N)^4\big(E(a',N)-E(a,N)\big)\longrightarrow 4e^{-6}
 \quad\big(\theta(a)<1/3<\theta(a')\big).
\]
For odd \(N\ge5\), the class \(\{2,N-2\}\) lies strictly above every such lower-side class and strictly below every such upper-side class. With the same scaling, its positive gaps from the lower and upper sides tend respectively to \(3e^{-6}\) and \(e^{-6}\). These limits are uniform over the indicated choices and impose no condition for an empty side.
