# Proof

We first show why capture of the critical points suffices, including at a one-sided attracting fixed point of the return map. We then construct two maps between the visits nearest zero. Their composition locates the last loss of locking. The order of the remaining visits determines how the thresholds split. We compare labels at a common step size, down to the first power of the tail size at which their visits differ.

## 1. A basin argument on the real line

Write \(F=F_\eta\) and \(s(z)=\sigma(z)(1-\sigma(z))\). Suppose \(\eta>4\). The two critical points are \(\pm C\), where \(C=\operatorname{arcosh}(\eta/2-1)\). Off them the Schwarzian derivative \(SF=F'''/F'-\tfrac32(F''/F')^2\) is negative, since
\[
 (F')^2 SF=\eta s\big(6s-1-\eta s/2\big)<0,\qquad 0<s\le1/4 .
\]
We use the chain rule \(S(f\circ g)=(Sf\circ g)(g')^2+Sg\), obtained by differentiation. In particular any iterate has negative Schwarzian wherever its derivative is nonzero.

**Basin criterion.** Suppose a periodic orbit \(O\) has basin \(\mathcal B\) and
\[
 -C<\log(q/(1-q))<C,\qquad
 F^j(\{-C,C\})\subset\operatorname{int}\mathcal B
 \quad\text{for every integer }j\ge0 .
\]
Then every other periodic orbit is strictly repelling and the basin of \(O\) has full measure.

In fact, \(F(C)<C\) and \(F(-C)>-C\). Repeatedly taking the right increasing inverse starting at \(C\) yields a strictly increasing sequence tending to \(+\infty\), since a finite limit would be a fixed point there. The left inverse starting at \(-C\) gives a sequence tending to \(-\infty\). All these points belong to the basin interior by continuity. Choose endpoints \(A,B\) from the left and right sequences sufficiently far out that \(J=[A,B]\) contains both critical values and \(O\) in its interior and \(F(J)\subset\operatorname{int}J\). This inclusion follows by checking the critical values and the two endpoint images. Every point eventually enters \(J\), since outside it the map is increasing on each tail and moves toward \(J\) with no fixed point there.

Suppose a point \(y\) of another cycle of period \(p\) has multiplier of absolute value at most one. Put \(G=F^{2p}\). Then \(0<G'(y)\le1\), since the critical points converge to \(O\). Take the maximal open interval in \((A,B)\) containing \(y\) on which \(G'>0\). Its endpoints converge to \(O\), being endpoints of \(J\) or preimages of critical points. On this interval \(1/\sqrt{G'}\) is strictly convex, by the identity
\[
 (1/\sqrt{|G'|})''=-\tfrac12 (SG)/\sqrt{|G'|}.
\]
There is a side of \(y\) with \(G(x)\) strictly between \(x\) and \(y\) near \(y\). For derivative below one this holds on both sides. For derivative one it follows from Taylor expansion, since if \(G''(y)=0\) then \(G'''(y)<0\). Extend this strict inequality along the chosen side until the next fixed point or the interval endpoint. If the inequality extends to the interval endpoint, that endpoint either iterates monotonically to \(y\), contradicting convergence to \(O\), or is fixed by \(G\). The latter would require \(G'\ge1\) at the endpoint by the one-sided inequality. This is impossible since \(A,B\) map strictly inside \(J\) and all other possible endpoints have \(G'=0\). Thus the other end of the segment is a fixed point with derivative at least one. If \(G'(y)<1\), extend on both sides. We now have two fixed endpoints with derivatives at least one, with \(y\) itself used as one endpoint in the neutral case. Strict convexity gives \(G'>1\) throughout the open segment between them, impossible by the mean value theorem.

For the measure assertion, let \(K\) be \(J\) minus the open interior of the basin. This compact set is forward invariant because a preimage of a basin interior point is a basin interior point. It avoids the critical points. We give the details to cover even the case where \(O\) meets \(K\).

For any nonconverging point \(x\in J\) (meaning it does not converge to \(O\)), pass to a sequence of integers \(n\to\infty\) with \(F^n(x)\to y\in K\setminus O\). There is an open interval \(V\) centered at \(y\) inside \(J\) whose closure avoids \(O\) and all forward images, including time zero, of \(A,B,\pm C\). Indeed these four orbits lie in the basin interior and accumulate only on \(O\). The chosen endpoint sequences map into the critical points, so their images also satisfy the interior condition.

Let \(W\) be the concentric open half-length subinterval of \(V\). For all large selected \(n\), an inverse branch \(g_n\) of \(F^n\) on \(V\) takes \(F^n(x)\) to \(x\) in \(J\). Indeed the maximal monotonicity interval around \(x\) cut out by the zeros of \((F^n)'\) and the endpoints of \(J\) has boundary values outside \(\overline V\). The chain rule gives \(Sg_n>0\), so \(1/\sqrt{|g_n'|}\) is positive concave. Its values on \(W\) differ by a factor at most three by comparison with chords to the ends of \(V\) (or by taking limits from inside). Thus the ratio of any two absolute derivatives on \(W\) is at most nine. In particular \(\sup_W |g_n'|\le9|J|/|W|\), where bars on intervals denote length.

We claim \(K\) has empty interior. Otherwise an open subinterval in \(K\) contains a nonconverging \(x\), since an interval of converging points would be in the basin interior. For any sufficiently small open interval \(U\) around this \(x\) inside \(K\), the images \(F^n(U)\) along the selected subsequence have lengths bounded away from zero. Indeed \(F^n(x)\) is eventually in the middle half of \(W\), and the uniform upper derivative bound for \(g_n\) sends a fixed-radius neighborhood of \(F^n(x)\) into \(U\). Thus two images \(F^i(U), F^{i+k}(U)\) overlap for some \(i\ge0,k>0\). The union of the intervals \(F^{i+jk}(U)\) for integers \(j\ge0\) is an interval by successive overlaps, lies in \(K\), and maps into itself under \(F^k\). On it \(F^{2k}\) is increasing, since no forward image meets a critical point. All its iterates there converge monotonically to fixed points in the closure. The preimages of all strictly repelling cycles are countable since the iterates are real analytic, with isolated fixed points (no iterate is the identity, as seen on the far right tail), and \(F\) is at most three-to-one. A strictly repelling cycle can be approached only by landing on it, by local expansion of a return and continuity around the finitely many distinct phases. Thus all points of this interval except at most countably many converge to \(O\).

To see the contradiction directly, \(F^{2k}\) has only finitely many fixed points on \(J\) by analyticity. A nonempty open subinterval of the union avoiding them has its points moving in the same direction to the same limiting fixed point, by monotonicity and the absence of intervening fixed points. This limit must be in \(O\), giving an open interval of basin points in \(K\).

If nonconverging points had positive measure in \(J\), take a Lebesgue density point \(x\) of that measurable set belonging to it. The intervals \(g_n(W)\) containing \(x\) shrink in length to zero. Otherwise bounded distortion and the central position of \(F^n(x)\) put a common open neighborhood of \(x\) inside infinitely many of them. Every point of this neighborhood would visit \(W\) infinitely often, hence belong to \(K\), which has empty interior. Now \(W\) contains a nonempty open interval outside \(K\). Its inverse images under \(g_n\) consist of basin points and occupy a fixed positive fraction of \(g_n(W)\) by the derivative ratio bound. This contradicts density at \(x\). Finally null sets have null preimages under \(F\), by local smooth inverses off the two critical points and a countable cover. Eventual entry gives the claim on \(\mathbb R\).

## 2. The two-point case

For \(q=1/2\), \(F(z)=z-(\eta/2)\tanh(z/2)\). For \(0<\eta\le8\) every nonzero point strictly decreases in absolute value, so there is no two-cycle. For \(\eta>8\) put \(G=-F\). There is exactly one positive solution \(s_0\) of \(G(s_0)=s_0\), by strict decrease of \(\tanh(z/2)/z\) from \(1/2\) to zero on the positive axis, a consequence of strict concavity of the numerator. Then \(\pm s_0\) form a cycle and \(F'(s_0)=1-2s_0/\sinh s_0\) has absolute value below one.

As \(\eta\downarrow8\), \(s_0\) tends to zero by the same strict decrease, and \(F'(0)=1-\eta/4\) crosses \(-1\) at eight. The positive maximum of \(G\) on the positive axis is at \(C\). If \(C\ge s_0\), iteration of \(G\) from \(C\) decreases weakly to \(s_0\) by monotonicity on \([s_0,C]\). If \(C<s_0\), put \(M=G(C)>s_0\). On \([C,M]\), \(-1<G'\le0\), so \(G(M)>C\) and \(G\) is a contraction into this interval. Thus both critical points converge under \(F\) to the cycle by oddness. Its basin is open by strict attraction, so Section 1 applies and proves all assertions for \(N=2\).

## 3. Coordinates and uniform bounds

Throughout the rest of the proof \(N\ge3\). Vary \(h=\eta/N\ge6\) at fixed \(a,N\), and use \(t,d,w\) from the statement at this variable \(\eta\). Put
\[
 D(x)=-d'(x)=\eta s(x),\quad
 \rho=e^{-t},\quad d_0=d(t),\quad \epsilon=e^{-h}.
\]
Thus \(D(t)=2\), \(D(C)=1\), \(D'(x)=-D(x)\tanh(x/2)\), and
\[
 t>1.9,\quad 0<\rho<.15,\quad
 \eta\rho=2(1+\rho)^2<2.65,\quad d_0=2(1+\rho)<2.3,\quad
 \epsilon<.0025 .
\]
Here \(\eta\ge18\). Also \(d(C)<2<h\) since \(D(C)=1\) and \(C>0\). Hence \(\sigma(-C)<1/N\) and the fixed point is between the critical points as required in Section 1.

In derivatives with respect to \(h\), include the dependence \(\eta=Nh\). Then
\[
 0<t_h=\frac{1+\rho}{h(1-\rho)}<.23,\qquad
 w_h=1-d_0/h>.61.
\]
The latter cancellation uses \(D(t)=2\). At fixed \(h\), \(2t+d_0\) increases with \(\eta\) with derivative \(d_0/\eta\). Thus \(w(6)\le w(6)|_{N=3}<-.02\), and \(w\) increases to infinity with \(h\).

Use \(u\) for an offset from \(t\) in absolute value. Define
\[
 H(u)=d_0-d(t+u)-u
 =\frac{2(1+\rho)(1-e^{-u})}{1+\rho e^{-u}}-u,\qquad
 c=C-t,\qquad b=H(c).
\]
For \(u\ge-.25\), \(H\) is strictly concave, \(H(0)=0\), \(H'(u)=D(t+u)-1\), \(H'(0)=1\), and \(H\) attains its maximum at \(c\). We record the bounds
\[
\begin{split}
 &.69<c<.86,\quad .30<b<.40,\quad
 -.319<H(-.25)<-.297,\\
 &H(.45)>.27,\quad H(.42)>.26,\quad H(.02)>.019,\\
 &1.27<D(t+u)<2.57,\qquad
 -2.6<H''(u)<-.8\qquad(-.25\le u\le .45).
\end{split} \tag{1}
\]
For detail, \(H\) increases weakly with \(\rho\) for fixed \(u\), while \(D(t+u)=2(1+\rho)^2e^{-u}/(1+\rho e^{-u})^2\) increases with \(\rho\) for \(u>0\) and decreases for \(u<0\). Substituting \(0,.15\) gives the displayed single-point bounds and brackets \(c\) by testing \(D=1\). The lower estimate for \(b\) uses \(H(.69)\), and the upper uses the tangent at \(.86\) for \(\rho=.15\) on \([.69,.86]\). The second derivative bounds follow from \(D'\), using \(e^{-(t+u)}\le .15 e^{.25}\). All finite decimal bounds in the proof can be checked by rational arithmetic: sum the exponential series through degree 40 for a positive argument \(x\le9\), bound the remainder by the first omitted term divided by \(1-x/42\), and use reciprocals for negative arguments.

## 4. The two passages around the cycle

Assume \(w\ge-.02\). We use two maps \(B_+,B_-\) on
\[
 -.25\le u\le\max(c,w+.42).
\]
Let \(r\in\{1,\ldots,N-1\}\) be the inverse of \(a\) modulo \(N\). Starting at \(t+u\), take \(N-r\) steps of \(F\) and write the result as \(-(t+B_+(u))\). Starting at \(-(t+u)\), take \(r\) steps and write the result as \(t+B_-(u)\). Reflection \(z\mapsto-z\) exchanges labels \(a,N-a\), so it suffices to analyze \(B_+\) with arbitrary label. We will obtain
\[
 B_\pm(u)=w+H(u)+\Delta_\pm(u),\qquad
 |\Delta_\pm(u)|\le 4.4\epsilon<.012. \tag{2}
\]

Use the representatives \(a-N,\ldots,a-1\) modulo \(N\), starting at index \(0\) and adding \(a\) each step. Ignoring only errors **after** the initial step, the subsequent positions up to index \(-1\) are
\[
 kh+R,\qquad R=t+u+d(t+u)=t+d_0-H(u),\quad
 m=h-R=t+w+H(u).
\]
Indeed the initial update is \((a-N)h+R\), and the exact rule at any positive point adds \((a-N)h+d(|z|)\), at any negative point \(ah-d(|z|)\). For the nominal positions we have
\[
 R\ge t+1.6,\qquad m\ge t-.34 .
\]
For the second inequality use concavity of \(H\) and test the endpoints of the allowed interval. At \(w+.42\) use \(w+H(w+.42)\ge -.02+H(.40)>0\), since \(1+H'>0\) and \(H(.40)>.02\) by (1) and concavity. Thus the signs are positive at indices \(k\ge0\), negative otherwise. Index \(-1\) first occurs at time \(N-r\). Intermediate indices have absolute nominal positions \(R+jh\) or \(m+jh\), with each integer \(j\ge1\) occurring at most once of each kind.

If accumulated errors so far have magnitude at most \(.012\), the signs persist, and the sum of the absolute errors added at all intermediate indices is majorized by
\[
 \eta\rho e^{.012}(e^{-1.59}+e^{.34})
       \sum_{j\ge1}\epsilon^j
 \ <\ 4.4\epsilon<.012. \tag{3}
\]
This uses \(d(x)\le\eta e^{-x}\). Induction proves the assumed control for every prefix, including arrival at index \(-1\), and gives (2). Empty sums are zero and empty products are one. Reflection gives the second passage with identical estimates. In the original indices reflection takes the second passage's index \(k'\) to \(-1-k'\), so it continues the same modular addition. Whenever the offset returns to itself through these two maps in the indicated domain, the \(N\) signs therefore include exactly \(a\) positives and no zeros. Least period is \(N\), since repetition of a shorter block would give a common divisor of \(a,N\) greater than one.

Here and below both maps depend smoothly on \(u,h\). The chain rule gives
\[
 B_\pm'(u)=(D(t+u)-1)Q,\qquad
 Q=\prod_{\text{intermediate points }z}(1-D(z)),\qquad
 1-.012<Q\le1. \tag{4}
\]
The factors follow from \(F'=1-D\), evenness of \(D\), and (3), since \(D(z)\le d(|z|)\). In particular the maps are maximized at \(c\).

On \(J_0=[-.25,.45]\) both maps are strictly increasing and strictly concave. For concavity, each intermediate point has absolute \(u\)-derivative at most \(1.57\) by (1) and the intervening factors of size below one. Hence \(|Q'|\le1.57\cdot .012\) by \(|D'|\le D\), and (1),(4) give \(B_\pm''<0\).

We also need \(\partial_h B_\pm(u)>0\) on \(J_0\). First
\[
 \partial_h(w+H(u))=1-d(t+u)/h+(D(t+u)-2)t_h
 \ \ge\ 1-3/6-.73\cdot .23,
\]
using \(d(t+u)\le d_0 e^{.25}<3\). The nominal derivatives satisfy \(|R_h|\le1.57\cdot.23+3/6<1\), \(|m_h|<2\). At an intermediate index of distance type \(j\), the nominal position thus has absolute derivative at most \(j+2\). When propagating the derivative of the signed accumulated error, its old derivative is multiplied by \(1-D(z)\), and the new inhomogeneous term has magnitude at most \(d(|z|)(1/h+j+2)\), by differentiating the exact rule. Consequently \(|\partial_h\Delta_\pm|<.04\), using (3) with the weighted mean index \(\sum j\epsilon^j/\sum\epsilon^j=1/(1-\epsilon)<1.01\). This proves the desired strict increase.

## 5. A single fold followed by locking

First take \(-.02\le w\le .02\), an interval of \(h\) by Section 3. From (1),(2),
\[
 B_\pm(-.25)<-.25,\qquad
 .23<B_\pm(.45)\le B_\pm(c)<.45 .
\]
Define \(L=L(h)\in(-.25,.45)\) by \(B_+(L)=-.25\). It decreases strictly and smoothly in \(h\). On \([L,.45]\) put
\[
 T(u,h)=B_-(B_+(u)),\qquad P_0(u,h)=T(u,h)-u .
\]
Here \(T\) represents \(F^N(t+u)-t\). It is increasing in each variable with positive derivatives and \(T_{uu}<0\) by Section 4. The values of \(P_0\) at both endpoints are strictly negative. Its maximum is continuous in \(h\) by rescaling to a fixed interval, and strictly increasing since the domains expand and values strictly increase. At \(w=-.02\) it is negative by \(H(u)\le u\) and (2). At \(w=.02\), both maps take zero strictly above zero, so \(L<0\) and \(P_0(0,h)>0\).

There is therefore a unique \(h_*\) in this band where the maximum is zero. There is a unique zero \(u_*\) at that parameter, in the interior, with
\[
 (P_0)_u=0,\qquad (P_0)_{uu}<0,\qquad (P_0)_h>0 .
\]
Below it in the band there is no zero on the domain. Above it there are two interior zeros, the larger with \(0<T_u<1\) and the smaller with \(T_u>1\), by strict concavity. The derivative conditions give precisely a nondegenerate fold, since solving for \(h\) as a function of \(u\) gives a strict minimum with positive second derivative. In the original variables \(z=t+u,\ \eta=Nh\), the second space derivative at the fold is unchanged and the parameter derivative is \((P_0)_h/N\) since \((P_0)_u=0\). At every other point of the orbit the corresponding return is conjugate by a local iterate with nonzero space derivative, as the multiplier is one. Under a smooth parameter-dependent coordinate change \(y=\phi(z,\eta)\) the second space derivative of the displacement at a double fixed point is divided by \(\phi_z\), and the parameter derivative multiplied by \(\phi_z\), by the chain rule. This verifies the claimed signs throughout the orbit.

The two offset bounds in the characterization in the statement say exactly that \(u=z-t\in J_0\) and \(B_+(u)\in J_0\), equivalently \(L\le u\le .45\). The two return equations therefore single out the unique double root just found.

At or above this fold in the band let \(u_+\) be the largest zero and \(v_+=B_+(u_+)\). Both are in the interior of \(J_0\), since \(u_+>L\) and the image upper bound is strict. Iterates of \(T\) from \((u_+,.45]\) decrease to \(u_+\), since \(T\) increases and \(P_0<0\) there. Similarly points in \((v_+,.45]\) in the negative passage coordinate map into \((u_+,.45)\). Both \(B_+(c)>v_+\) and \(B_-(c)>u_+\) hold by strict increase up to \(c\). Thus both critical points enter open intervals of convergence, even at equality \(h=h_*\). All their forward images are basin interior points. Indeed the passage endpoints after the first passage are strictly inside the indicated intervals, and any earlier or intermediate point maps to such an interval by continuity. Sections 1 and 4 give full measure, strict repulsion of every other cycle, period and sign count.

For \(w\ge .02\) take the common interval \(J_1=[.02,w+.42]\). Its image under either passage lies strictly inside it. The upper bound follows from \(b<.40\) and (2). For the lower bound, \(w+H(.02)>.039\), and
\[
 w+H(w+.42)\ge .02+H(.44)>.28
\]
by (1), concavity and \(1+H'>0\). Use concavity on \(J_1\) and subtract at most \(.012\). Also \(B_\pm(c)\) lies inside \(J_1\) by (1),(2). On \(J_1\), \(|B_\pm'|<1\) by (4) since \(0<D(t+u)<2\). Compactness gives a contraction for each fixed parameter. The composition has a unique attracting fixed point there, and the opposite critical starting phase also converges to the same cycle, by the alternating passages. Section 1 again applies. At \(w=.02\) the full-measure cycles from the two arguments must agree. The simple attracting roots vary smoothly locally by the implicit function theorem and the strict interior bounds, so the attracting branch continues throughout \(h>h_*\).

## 6. Why this is the last threshold

Write \(\eta_*=Nh_*\). Suppose there were parameters approaching \(\eta_*\) strictly from below with a least-period \(N\) cycle of absolute multiplier at most one. Their points are uniformly bounded, since every nonconstant cycle has points on both sides of the unique fixed point (the increments sum to zero), and each step moves by at most \(\eta\). By passing to a subsequence one such point converges to a fixed point of \(F_{\eta_*}^N\) with derivative of absolute value at most one for that iterate. Its period divides \(N\), so it is nonrepelling for its own period. Section 1 at the fold forces it to be a point of the fold cycle. By taking a fixed number of further steps along the subsequence we may put the limit at \(t+u_*\), with \(t\) evaluated at the fold. But this is in the interior of the moving domain of Section 5, where there are no fixed points just below the fold. This contradiction proves the asserted open interval of failure, since a strictly repelling cycle can attract only a countable set. Together with Section 5 it proves \(E(a,N)=\eta_*\) under the infimum definition.

## 7. The first correction from the other visits

Evaluate all quantities at \(h=h_*\) for now. We have
\[
 |w|\le4.4\epsilon. \tag{5}
\]
Indeed summing the two fixed-cycle equations and using \(H(u)\le u\) gives the lower bound. If \(w>4.4\epsilon\), both maps would take zero above zero, contradicting the zero maximum of \(P_0\).

Reflection preserves locking, the threshold, and \(I\). We may thus orient the label so \(r<N/2\), since equality is impossible for a unit modulo \(N\ge3\). Then \(a\ne N-1\), so \(-2\) is a representative, and \(1\) is a representative exactly when \(I=1\). The visit to \(-2\) occurs at time \(N-2r\), and the visit to \(1\), when present, occurs at time \(r\). Both are strictly between \(0\) and \(N-r\). Thus all terms of type \(j=1\) are in the first passage. The second passage has none, since its reflected indices are \(-1-k\) for original indices \(k\).

Put \(S=d(t+h)-I\,d(t+d_0+h)\). We claim on \(J_0\) that
\[
 |\Delta_+(u)-S|\le7\epsilon|u|+44\epsilon^2,\qquad
 |\Delta_-(u)|\le4.4\epsilon^2. \tag{6}
\]
The terms of type \(j\ge2\) in either passage have total absolute size at most \(4.4\epsilon^2\) by (3). A negative intermediate visit contributes positively to \(\Delta_+\) because the output coordinate changes sign. Thus index \(-2\) contributes \(d\) evaluated at \(m+h\) perturbed by at most \(4.4\epsilon\), and index \(1\) contributes minus \(d\) at \(R+h\) with the same perturbation bound. Compared with the arguments in \(S\) the respective absolute displacements are at most
\[
 1.57|u|+8.8\epsilon,\qquad 1.57|u|+4.4\epsilon ,
\]
by (5) and \(|H(u)|\le1.57|u|\). On the intervening segments \(D\) is bounded by \(3.8\epsilon\) and \(.55\epsilon\) respectively, using \(2.65e^{.34+.012}<3.8\) and \(2.65e^{-1.59+.012}<.55\). This proves (6) by the mean value theorem.

On \(J_0\), (1) gives
\[
 u-1.3u^2\le H(u)\le u-.4u^2 .
\]
At the fold offsets \(u=u_*,v=B_+(u_*)\) sum the equations \(v=B_+(u), u=B_-(v)\). Then
\[
 2w+S\ge .4(u^2+v^2)-7\epsilon |u|-48.4\epsilon^2\ge-80\epsilon^2 .
\]
For the other direction test \(P_0\) at zero. This is admissible because \(|v_0|=|B_+(0)|\le8.8\epsilon<.25\). Hence
\[
 0\ge B_-(v_0)\ge 2w+S-(48.4+1.3\cdot8.8^2)\epsilon^2 .
\]
This proves the claimed bound with \(160\).

For \(N\ge5\), throughout the fold band \(h>7.5\), by \(w(7.5)|_{N=5}<-.02\) and monotonicity in \(N,h\). The function
\[
 U(h)=2w+d(t+h)
\]
for fixed \(N\) is strictly increasing for \(h\ge6\). Indeed \(U'(h)\ge 2\cdot .61-1.23\cdot2.65\epsilon>0\). Also
\[
 d(t+d_0+h)=\frac{\eta\rho e^{-d_0}\epsilon}{1+\rho e^{-d_0}\epsilon}
 \ \ge\ \frac{2e^{-2.3}}{1+.15\cdot .0025}\epsilon>.19\epsilon .
\]
Let \(h_i=E(a,N)/N\) for an interior numerator and \(h_e=E(1,N)/N\). If \(h_i\le h_e\), the bound just proved would give
\[
 .19e^{-h_i}-160e^{-2h_i}\le U(h_i)\le U(h_e)
 \le160e^{-2h_e}\le160e^{-2h_i},
\]
impossible since \(320e^{-7.5}<.19\). Reflection gives the equality of the two extreme thresholds. For \(N=3,4\) there are no coprime interior numerators.

## 8. Uniform limit

At the threshold, \(\eta=E(a,N)>6N\), so \(\rho\to0\) uniformly. The identity \(\eta\rho=2(1+\rho)^2\) gives \(t=\log\eta-\log 2-2\log(1+\rho)\). Since \(w\) is bounded and \(d_0=2(1+\rho)\), we have \(h\to\infty\) uniformly. Now (5) gives \(w\to0\) uniformly and
\[
 h-2\log\eta=w+d_0-2\log2-4\log(1+\rho)\longrightarrow 2-2\log2 .
\]
Finally \(h-2\log h=2\log N+O(1)\) with an absolute bound. Dividing by \(h\) gives \(2\log N/h\to1\) uniformly, as required.

Now compare \(h_i,h_e\) from Section 7. By (5) and \(w_h>.61\), \(h_i-h_e=o(1)\) uniformly. Hence \(e^{-h_i}/e^{-h_e}\to1\). On the segment between them \(U'=2+o(1)\) uniformly, by \(w_h=1-d_0/h\) and
\[
 \left|\frac{d}{dh}d(t+h)\right|\le (1/h+1.23)\,2.65e^{-h}.
\]
Using Section 7 at both thresholds gives
\[
 U(h_i)-U(h_e)=(2e^{-2}+o(1))e^{-h_e}
\]
because \(\eta\rho\to2,\ d_0\to2\) in the formula for \(d(t+d_0+h)\) and the combined absolute remainder is at most \(320e^{-2h_e}\). Thus \(h_i-h_e=(e^{-2}+o(1))e^{-h_e}\) by the mean value theorem. The two limits already proved give
\[
 e^{-h_e}=(4e^{-2}+o(1))/E(1,N)^2
         =(e^{-2}+o(1))/(N\log N)^2 .
\]
Multiplying the gap in \(h\) by \(N\) proves the stated limit for the gap from the extreme numerators. All little-oh terms here tend to zero uniformly over the interior numerators.

## 9. Comparing two labels at a common step size

Use the representatives and \(p,M,J,K,L,\kappa\) in the ordering statement. Inversion takes reflection to \(r\mapsto N-r\), so the choice is unique. A separating fraction exists by density. If there were two of smallest denominator \(M\), say with numerators \(p<q_1\), then
\(p/M<p/(M-1)\le(q_1-1)/(M-1)<q_1/M\) would contradict minimality. The open interval is in \((0,1/2)\), so \(M\ge3\). The two values of \(m(\cdot)\) are distinct since we took one numerator per reflection class. Hence \(2J+1<N\), and if \(K=0\) then \(|L|=1\). If \(K>0\) then \(\kappa\ge3\). In particular \(\kappa\) is negative precisely when \(m(a')<\min(M-1,m(a))\). In that case \(a'=N-m(a')\). Indeed if \(a'=m(a')\) then \(\theta(a')=c_1/a'+1/(Na')\) for an integer \(c_1\). Since \(a'>1\) and the endpoints are separated by at least \(1/N\), this would put \(c_1/a'\) strictly between them.

Write \(h_i=E(i,N)/N\) for \(i=a,a'\) in the rest of the proof. When \(J=1\), the first representative is 1, since it has the smallest possible inverse. Thus \(\kappa=1\) and Section 7 proves the sign. To prove the sign for \(J\ge2\) it suffices to work with \(N\ge7\), since below seven there is at most one interior reflection class. We will also allow \(J=1\) in the quantitative argument for \(N\ge7\).

Let \(h\) be **either** \(h_a\) or \(h_{a'}\), and use the common parameters of Sections 3–4, including \(\epsilon=e^{-h}\). Use \(A,B,W\) from the ordering statement evaluated at this \(h\), so \(B=\eta\rho\), \(W=w_h\). For \(N\ge7\) we have
\[
\begin{gathered}
 h>8.5,\quad \rho<.04,\quad \epsilon<.00021,\quad N\epsilon<.0015,\\
 2<B<2.17,\qquad .249<A<.30,\qquad |w|\le4.4\epsilon .
\end{gathered} \tag{7}
\]
In fact at \(N=7,h=8.5\) one has \(t>3.27\), hence \(w<-.02\). Use monotonicity as in Section 3, then \(N\epsilon=B\rho e^{-d_0-w}/h\) and (5).

Denote the passage maps by \(B^i_\pm\), and the displacement \(P_0\) of Section 5 by \(P_i\). Take \(u\) to be the fold offset of the label whose threshold is being used. For its companion offset \(v\), the two passage equations give \(|u-v|\le8.8\epsilon\), by \(H(x)\le x\). From (3),(4) each product \(Q\) is at least \(1-4.4\epsilon\). The two passage derivatives multiply to one. At least one offset is nonpositive, and at least one is \(\ge-6\epsilon\), since at \(x<-6\epsilon\) in \(J_0\) the derivative is at least \((1+4.8\epsilon)(1-4.4\epsilon)>1\) by (1). Thus
\[
 |u|,|v|\le15\epsilon,\qquad |B^i_+(u)|\le24\epsilon\quad(i=a,a'),
 \tag{8}
\]
where the last bound uses (2) to change labels. In particular both tests are in the domains of Section 5.

The mean value theorem gives, with \(v_a=B^a_+(u)\),
\[
 \mathcal D=P_a(u,h)-P_{a'}(u,h)
 =\lambda (B^a_+-B^{a'}_+)(u)+(B^a_--B^{a'}_-)(v_a),
 \qquad |\log\lambda|\le70\epsilon . \tag{9}
\]
Indeed \(\lambda\) is a derivative of \(B^{a'}_-\) between the two first images. On that interval \(|H'-1|\le 2.6\cdot24\epsilon\) by (1), and \(1-4.4\epsilon\le Q\le1\). Use \(|\log(1+x)|\le |x|/(1-|x|)\) for \(|x|<1\).

We will prove the explicit estimate
\[
 \left|\epsilon^{-J}\mathcal D-A(2BK+L)\right|
 \ \le\ \big(115\cdot5.24+18+90\cdot1.31(J-1)+2(J+1)\big)\epsilon
 \ <\ .23 . \tag{10}
\]
The factor \(\lambda\) matters because individual passages can change much more than their sum.

## 10. The cost of changing the visits

In each passage use the local coordinates of the first passage, reflecting the second one. For the common input \(x=u\) or \(v_a\) put \(R=t+d_0-H(x)\) and \(m=h-R\) as in Section 4. Here \(m\) without an argument denotes a distance. Starting with \(e=0\), a list of intermediate visits updates the signed position error by
\[
 \begin{array}{ll}
  e\mapsto e+d(X+e), & X=R+jh \quad\text{(local positive of type }j\text{)},\\
  e\mapsto e-d(Y-e), & Y=m+jh \quad\text{(local negative of type }j\text{)}.
 \end{array} \tag{11}
\]
The passage output is \(w+H(x)-e_{\rm final}\). We apply these operations also to rearranged or shortened lists. Each integer type \(j\ge1\) occurs at most once per local sign in a passage. Consequently (3) still bounds every prefix by \(4.4\epsilon\) in absolute value. Any suffix transmits a change of input error by a factor in \([1-4.4\epsilon,1]\), provided the intervening errors satisfy the same bounds. This follows from the derivative product as in (4). For a comparison of two lists with a common suffix, intermediate values between the two entering errors stay between their corresponding trajectories by monotonicity of each update there. The geometric majorant (3) thus applies also to the derivative along such interpolations.

First delete all types above \(J\) in both labels. Each deletion costs at most the size of the deleted term, by the suffix bound. By (3) summed from \(J+1\), the combined cost in (9) is at most \(4\cdot e^{70\epsilon}\cdot4.4\epsilon^{J+1}<18\epsilon^{J+1}\).

Here are two local comparisons for the remaining lists. We include the weight \(\lambda\) for the first passage and weight one for the second.

* **Insertion.** Inserting a local positive of type \(j\) changes the weighted output by \(-A\epsilon^j e^\delta\), and inserting a local negative by \(+B\epsilon^j e^\delta\), with \(|\delta|\le110\epsilon\) in either case. Indeed \(|H(x)|\le25\epsilon\) by (8) and \(|H(x)-x|\le1.3x^2\). The logarithmic correction in the exponential numerator of \(d\) has magnitude at most \((25+4.4+4.4)\epsilon\) by (7) and the prefix bound. For any argument \(s\) here, \(e^{-s}\le .04\epsilon e^{34\epsilon}<.05\epsilon\), so the denominator adds at most \(.05\epsilon\) in logarithm. The suffix costs at most \(4.5\epsilon\) in logarithm, and the weight at most \(70\epsilon\).
* **Adjacent exchange.** The weighted output for a local positive of type \(j\) followed by a local negative of type \(\ell\), minus the output in the opposite order, is
\[
 2AB\epsilon^{j+\ell}e^\delta,\qquad |\delta|\le 85\epsilon . \tag{12}
\]
To see this, take \(X=R+jh,\ Y=m+\ell h\), and write \(x_1=d(X+e),\ y_1=d(Y-e)\) at the common prefix. Before the suffix and weight, including the output minus sign, the difference is
\[
  d(Y-e-x_1)-d(Y-e)+d(X+e-y_1)-d(X+e).
\]
By the mean value theorem it is the sum of \(x_1D(Y-e-\xi)\) and \(y_1D(X+e-\zeta)\), with \(0\le\xi\le x_1,\ 0\le\zeta\le y_1\). Each product has exponential numerator \(\eta^2 e^{-X-Y}\) times \(e^\xi\) or \(e^\zeta\). The common factor is exactly \(AB\epsilon^{j+\ell}e^{-w}\), since \(R+m=h\). Each of the three denominator factors per product costs at most \(.05\epsilon\) in logarithm, using the prefix bound also after the first update. Since \(x_1,y_1\le4.4\epsilon\), the total logarithmic error including suffix and weight is bounded by \((4.4+4.4+3\cdot .05+4.5+70)\epsilon<85\epsilon\), as claimed.

## 11. The arithmetic of the lists

In the original indexing the truncated lists use indices \(j,-1-j\) for \(1\le j\le J\), ordered by the fractional parts \(\{k\theta\}\) of \(k\theta\), with cuts at time zero (index \(0\)) and \(1-\theta\) (index \(-1\)). Here \(\theta\) is the endpoint belonging to the label in question. In passage two the local signs are reversed and types unchanged. Include both cuts when considering the order. Indeed index \(k\) occurs at the step congruent to \(kr\) modulo \(N\), as the index advances by the numerator at each step. At each endpoint all these times are distinct since \(2J+1<N\).

**Missing indices.** Complete both lists at each endpoint by including any missing index from the truncated range, assigning it by the same time rule. For a representative \(i\) the only possible omission is when \(m(i)=J\). If \(i=J\), index \(J\) is missing and has time \(1/N\), in passage one. If \(N-i=J\), index \(-1-J\) is missing and has time \(1-\theta+1/N\), in passage two since \(r>1\) in this case. Both insertions are local positives. Undoing them therefore contributes \(AL\epsilon^J\) to the difference (9) up to the insertion errors. At most one insertion is needed across the two labels.

**Changes of passage.** As the time parameter moves from \(\theta(a)\) to \(\theta(a')\), a collision of indices \(k,l\) requires a fraction of reduced denominator dividing \(|k-l|\). Wrapping at zero is a collision with index zero. The largest possible difference from either cut is \(J+1\le M\). If \(J+1<M\), no index changes passage. If \(J+1=M\), the only cut collisions are at \(p/M\). Index \(J=M-1\) crosses \(-1\) from passage one to two, and index \(-1-J=-M\) wraps from just after zero to just before one. Both therefore move from the first passage to the second. Temporarily remove these indices at both endpoints. In restoring them, the first passage on the left contributes leading terms \((-A+B)\epsilon^J\), the second on the right contributes \((B-A)\epsilon^J\). These cancel in (9). Including the possible missing index, the sum of absolute leading insertion coefficients is at most \(2(A+B)+A<5.24\). Each incurs relative error at most \(115\epsilon\), since \(e^{110\epsilon}-1\le115\epsilon\). This argument also works when a temporarily removed index was itself inserted to complete a list.

**Changes within a passage.** The remaining lists have the same members per passage at both endpoints. Sort one order into the other by adjacent exchanges, moving each next desired member left to its place. Each inverted pair is exchanged once, and no others are exchanged. Same-sign pairs cannot invert since the index difference is below \(M\) and no remaining index wraps. For an original positive \(j\) and negative \(-1-\ell\), inversion requires \(j+\ell+1\ge M\). In particular \(s=j+\ell\ge J\). For \(s\ge J+1\) there are at most \(s-1\) pairs at that sum across both lists. By (12), \(2AB<1.31\), and (7), their total cost is bounded by
\[
 1.4\sum_{s\ge J+1}(s-1)\epsilon^s
 \le 2(J+1)\epsilon^{J+1}.
\]

Equality \(s=J\) requires \(M=J+1\). In this case the pairs have \(j=1,\ldots,M-2\) and negative index \(j-M\). All collide just once, at \(p/M\), with original positive first on the left since their time difference there is locally \(M\theta-p<0\). Their collision times \(\{jp/M\}\) run through the nonzero multiples of \(1/M\) below one except \(1-p/M\), by coprimality. Thus \(M-1-p\) exchanges are in passage one and \(p-1\) in passage two. They have opposite signs in (12) due to reflection. This gives \(2ABK\epsilon^J\) with absolute error at most \(1.31(J-1)90\epsilon^{J+1}\), using \(e^{85\epsilon}-1\le90\epsilon\).

Adding the bounds proves the first inequality of (10). For the second use \((J+1)\epsilon\le N\epsilon/2<.00075\) and \(\epsilon<.00021\). In particular \(\mathcal D\) has the sign of \(\kappa\) at either test, since \(|A(2BK+L)|\ge A>.249\).

## 12. From displacement to threshold gaps

If \(\kappa>0\), test (9) at the fold for \(a'\). Then \(P_a>0\) there, forcing \(h_{a'}>h_a\) by Section 5. If \(\kappa<0\), test at the fold for \(a\) to obtain \(P_{a'}>0\), forcing \(h_a>h_{a'}\). This proves the full ordering, including the smaller denominators by Section 9. Reflection classes have size two, so their distinct thresholds number \(\varphi(N)/2\).

For the gap estimate write \(h=h_a\), \(\epsilon=e^{-h}\), \(g=h_{a'}-h_a\), and use an overtilde for evaluation at \(h_{a'}\). All big-O constants in what follows are absolute. By (5) and \(w_h>.61\),
\[
 |g|\le(4.4/.61)(\epsilon+\widetilde\epsilon)=O(\epsilon),
\]
since both parameters are in the same band of length at most \(.04/.61\). Throughout the connecting interval \(w=O(\epsilon)\). Write \(u_a,u_{a'}\) for the two fold offsets. Both are \(O(\epsilon)\) by (8), so for either test offset and either label the first image is \(O(\epsilon)\) by (2). In particular for sufficiently large \(N\) these tests are admissible on the whole interval. At such offsets
\[
 \partial_h P_i=2W+O(\epsilon)\qquad(i=a,a')
\]
uniformly on the interval, with \(W\) evaluated at \(h_a\). Indeed the parameter derivative of each passage is \(w_h+O(\epsilon)\) by the two derivative estimates at the end of Section 4 (the weighted sum there is \(O(e^{-h})\)), and its space derivative is \(1+O(\epsilon)\) by (1),(3),(4). Also \(w_h=1-d_0/h\) has bounded derivative by Section 3.

Let \(\mathcal D_a,\mathcal D_{a'}\) denote (9) at the respective tests. The two zero maxima and the mean value theorem give
\[
 \frac{\mathcal D_{a'}}{2W+O(\epsilon)}
 \ \le\ g\ \le\
 \frac{\mathcal D_a}{2W+O(\epsilon)} . \tag{13}
\]
Indeed \(P_a(u_{a'},h_{a'})=\mathcal D_{a'}\) and \(P_a(u_{a'},h_a)\le0\), giving the lower bound. Likewise \(P_{a'}(u_a,h_a)=-\mathcal D_a\) and \(P_{a'}(u_a,h_{a'})\le0\), giving the upper bound. Both denominators are positive.

By Section 8, \(N\epsilon=o(1)\), so \(\widetilde\epsilon^J/\epsilon^J=e^{-Jg}=1+o(1)\) uniformly. Equations (10),(13) now give \(|g|=O((J+1)\epsilon^J)\). Consequently \(J|g|=O(\epsilon)\), since \(J(J+1)\epsilon^{J-1}\) is bounded for all \(J\ge1\) by a convergent power series at \(.00021\). Thus the ratio of powers is actually \(1+O(\epsilon)\). The functions \(A,B\) have bounded derivatives by \(B=2(1+\rho)^2\), \(d_0=2(1+\rho)\) and Section 3. Substituting (10) at both ends of (13) therefore gives
\[
 2W\epsilon^{-J}g=A(2BK+L)+O((J+1)\epsilon).
\]
Since \(A=2e^{-2}+O(\rho)\), \(B=2+O(\rho)\) and \(N\rho=B/h=o(1)\), this equals \(2e^{-2}\kappa+o(1)\) with uniform **absolute** error. The ratio version follows from \(|\kappa|\ge1\) and \(W\to1\).

The factor \(W\) in the absolute-error statement is significant. For instance, take \(N=6k+1\) with integer \(k\ge2\) and inverses \(2,3\). The representatives are \(3k+1,4k+1\), and the first separating denominator is \(2k+1\) with numerator one, since the interval is \((2/N,3/N)\). Thus \(\kappa=8k-5\). Dropping \(W\) from the normalized formula would introduce an error of order \(k/\log k\) by Section 8.

Finally if \(m(a),m(a')\ge3\) and the endpoints straddle \(1/3\), then \(p/M=1/3,\ J=2,\ \kappa=4\). For odd \(N\ge5\) the class with \(m=2\) has representative \(N-2\) and inverse \((N-1)/2\). Its \(\theta\) exceeds \(1/3\) and is the largest available. Against a lower-side class with \(m\ge3\) this gives \(J=2,\ \kappa=3\). Against an upper-side class with \(m\ge3\) it gives \(M>3,\ J=2,\ \kappa=-1\). The three limits follow from the ratio formula and \(e^{-h}=(e^{-2}+o(1))/(N\log N)^2\) uniformly by Section 8.
