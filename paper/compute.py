"""Reproducible computations for the paper.

Uses the standard library and the helper ouropen_emit.py, which writes the
results. There are no input files. The program checks the decimal
inequalities of the proof in exact rational arithmetic, replays the modular
itineraries and the exchange counts, encloses sample folds with fixed-point
interval arithmetic, and writes the two tables to numbers.json. The step sizes in the tables
come from Newton iteration at high precision. The scan below the last
threshold is a floating-point experiment without error bounds.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import acosh, exp, gcd

from ouropen_emit import Emitter


def f(x):
    # Decimal literals are read via their short decimal strings.
    return Fraction(str(x))


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


@lru_cache(None)
def exp_bounds(x):
    """Enclose exp(x) by the positive Taylor sum and geometric remainder."""
    x = f(x)
    if x < 0:
        lo, hi = exp_bounds(-x)
        return 1 / hi, 1 / lo
    check(x <= 9, "series range")
    term = total = f(1)
    for k in range(1, 41):
        term *= x / k
        total += term
    return total, total + term * x / 41 / (1 - x / 42)


def lo(x):
    return exp_bounds(x)[0]


def hi(x):
    return exp_bounds(x)[1]


def cosh_upper(x):
    return (hi(x) + hi(-x)) / 2


def cosh_lower(x):
    return (lo(x) + lo(-x)) / 2


def H(u, rho, upper=False):
    # H decreases as the substituted value of exp(-u) increases.
    u, rho = f(u), f(rho)
    v = lo(-u) if upper else hi(-u)
    return 2 * (1 + rho) * (1 - v) / (1 + rho * v) - u


def D(u, rho, upper=False):
    u, rho = f(u), f(rho)
    v = hi(-u) if upper else lo(-u)
    check(rho * hi(-u) < 1, "monotone D in exponential argument")
    return 2 * (1 + rho)**2 * v / (1 + rho * v)**2


def check_bounds():
    p, e, err = f(.15), f(.0025), f(.012)
    check(cosh_upper(1.92) < f(3.5) < cosh_lower(1.93), "t at eta=18")
    check(hi(-1.92) < p and hi(-6) < e, "rho and epsilon")
    check(6 - 2*f(1.92) - 2*(1 + lo(-1.93)) < f(-.02), "w(6)")
    check(cosh_upper(2.8) < f(37.5)/4 - 1, "t at eta=37.5")
    check(f(7.5) - 2*f(2.8) - 2 < f(-.02), "w(7.5)")
    check(2*(1+p)**2 < f(2.65) and 2*(1+p) == f(2.3), "tail constants")
    check((1+p)/(6*(1-p)) < f(.23) and 1-f(2.3)/6 > f(.61), "t_h, w_h")
    check(D(.69, 0) > 1 > D(.86, p, True), "critical offset")
    check(H(.69, 0) > f(.30), "lower maximum")
    check(H(.86, p, True) + f(.17)*(1-D(.86, p)) < f(.40), "upper tangent")
    check(f(-.319) < H(-.25, 0) and H(-.25, p, True) < f(-.297), "left edge")
    for u, bound in [(.45, .27), (.42, .26), (.02, .019), (.40, .02), (.44, .26)]:
        check(H(u, 0) > f(bound), "H at " + str(u))
    check(D(.45, 0) > f(1.27) and D(-.25, 0, True) < f(2.57), "D range")
    v = p*hi(.25)
    check(f(1.27)*(1-v)/(1+v) > f(.8), "curvature")
    check(f(.319) + f(.02) < f(.34), "m lower bound")
    geom = f(2.65)*hi(err)*(hi(-1.59)+hi(.34))/(1-e)
    check(geom < f(4.4) and f(4.4)*e < err, "geometric tail")
    check(f(1.57)**2 * err < f(.8)*(1-err), "passage concavity")
    check(f(2.3)*hi(.25) < 3 and f(1.57)*f(.23)+f(.5) < 1, "R_h")
    check(1/(1-e) < f(1.01), "weighted index")
    check(err*(f(1)/6+2+f(1.01)) < f(.04) < 1-f(.5)-f(.73)*f(.23),
          "parameter monotonicity")
    check(f(.02)-f(.297)+err < f(-.25), "left exit")
    check(f(.27)-f(.02)-err > f(.23) and f(.02)+f(.40)+err < f(.45), "right edge")
    check(f(.019) > err and f(.40)+err < f(.42), "contraction interval")
    check(f(2.65)*hi(f(.34)+err) < f(3.8), "negative visit")
    check(f(2.65)*hi(-f(1.59)+err) < f(.55), "positive visit")
    check(f(1.57)*(f(3.8)+f(.55)) < 7, "offset error")
    check(f(3.8)*f(8.8)+f(.55)*f(4.4)+f(4.4) < 44, "constant error")
    check(f(48.4)+49/(4*f(.4)) < 80, "lower correction")
    check(f(8.8)*e < f(.25) and f(48.4)+f(1.3)*f(8.8)**2 < 160, "upper correction")
    check(2*f(.61) > f(1.23)*f(2.65)*e, "U increasing")
    check(2*lo(-2.3)/(1+p*e) > f(.19) > 320*hi(-7.5), "strict separation")
    check(f(4.4)/f(.61) < f(7.22) and f(7.22)*hi(-6) < f(.018), "enclosure")


def check_indices():
    count = 0
    for n in range(3, 151):
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            count += 1
            r = pow(a, -1, n)
            route = []
            k = 0
            for _ in range(n):
                route.append(k)
                k += a-n if k >= 0 else a
            check(k == 0 and sorted(route) == list(range(a-n, a)), "rotation")
            check(route[n-r] == -1 and sum(k >= 0 for k in route) == a, "phase and signs")
            reflected = [-1-k for k in route[n-r:] + [0]]
            check(reflected[0] == 0 and reflected[-1] == -1, "reflection endpoints")
            for x, y in zip(reflected, reflected[1:]):
                check(y-x == (-a if x >= 0 else n-a), "reflection step")
            if 2*r < n:
                check(0 < n-2*r < n-r and route[n-2*r] == -2, "negative neighbor")
                check((1 in route) == (a > 1), "positive neighbor existence")
                if a > 1:
                    check(route[r] == 1 and r < n-r, "positive neighbor")
                check(not ({1, -2} & set(reflected)), "second passage")
    return count


def check_comparison_bounds():
    e, p = f(.00021), f(.04)
    check(cosh_upper(3.27) < 7*f(8.5)/4-1 and f(8.5)-2*f(3.27)-2 < f(-.02),
          "band at N=7")
    check(hi(-3.27) < p and hi(-8.5) < e, "small parameters")
    check(2*(1+p)**2 < f(2.17) and 2*(1+p) == f(2.08), "B and d0")
    check(2*lo(-2.08) > f(.249) and f(2.17)*hi(-2) < f(.30), "A")
    check(f(2.17)*p*hi(-1.98)/f(8.5) < f(.0015), "N epsilon")
    check(f(4.8)-f(4.4)-f(4.8)*f(4.4)*e > 0, "fold derivative")
    check(6+f(8.8) < 15 and 15+f(8.8) < 24, "offsets")
    check(24+f(1.3)*24**2*e < 25, "H on offsets")
    q = f(4.4)/(1-f(4.4)*e)
    slope = f(2.6)*24
    check(q < f(4.5) and q+slope/(1-slope*e) < 70, "log weights")
    check(4*hi(70*e)*f(4.4) < 18, "deletions")
    check(25+f(8.8) < 34 and p*hi(34*e) < f(.05), "log denominators")
    check(34+f(.05)+f(4.5)+70 < 110, "insertion log error")
    check(f(8.8)+3*f(.05)+f(4.5)+70 < 85, "exchange log error")
    # exp(x)-1 <= x exp(x) for x >= 0.
    check(110*hi(110*e) < 115 and 85*hi(85*e) < 90, "relative errors")
    check(2*(f(.30)+f(2.17))+f(.30) == f(5.24), "insertion weights")
    check(2*f(.30)*f(2.17) < f(1.31) and f(1.31)*hi(85*e) < f(1.4),
          "exchange weights")
    check(f(1.4)/(1-e)**2 < 2, "higher exchange tail")
    check((115*f(5.24)+18)*e + (90*f(1.31)+2)*f(.00075) < f(.23) < f(.249),
          "strict sign margin")


def representatives(n):
    return [(r, pow(r, -1, n)) for r in range(1, (n+1)//2) if gcd(r, n) == 1]


def comparison(n, left, right):
    r, a = left
    s, b = right
    for den in range(3, 2*n+1):
        p = r*den//n + 1
        if p*n < s*den:
            break
    else:
        raise ArithmeticError("no separating fraction")
    check(gcd(p, den) == 1 and 2*p < den and (p+1)*n >= s*den, "separator")
    m, other = min(a, n-a), min(b, n-b)
    j = min(den-1, m, other)
    k = (den-2*p) if j == den-1 else 0
    coeff = 4*k + (j == m) - (j == other)
    check(2*j+1 < n and coeff != 0, "comparison nondegeneracy")
    check(coeff > 0 or b == n-other, "exception orientation")
    return j, den, p, coeff


def check_pairs():
    count = 0
    for n in range(3, 151):
        for left, right in combinations(representatives(n), 2):
            count += 1
            j, den, p, coeff = comparison(n, left, right)
            indices = list(range(1, j+1)) + list(range(-1-j, -1))
            orders = []
            for r, a in (left, right):
                times = {k: k*r % n for k in indices}
                check(len(set(times.values()) | {0, n-r}) == len(indices)+2,
                      "distinct cuts")
                missing = [k for k in indices if not a-n <= k < a]
                expected = [j] if a == j else ([-1-j] if n-a == j else [])
                check(missing == expected, "truncation")
                if missing:
                    check(times[missing[0]] == (1 if a == j else n-r+1),
                          "missing visit time")
                orders.append({k: (int(t > n-r), t) for k, t in times.items()})
            one, two = orders
            moved = {k for k in indices if one[k][0] != two[k][0]}
            check(moved == ({j, -1-j} if j == den-1 else set()), "passage changes")
            check(all(one[k][0] == 0 for k in moved), "passage direction")
            counts = [0, 0]
            for x, y in combinations([k for k in indices if k not in moved], 2):
                if (one[x] < one[y]) == (two[x] < two[y]):
                    continue
                check(x > 0 > y and x-y >= den and one[x][0] == one[y][0],
                      "inverted indices")
                if x-y == j+1:
                    check(one[x] < one[y], "leading direction")
                    counts[one[x][0]] += 1
            check(counts == ([den-1-p, p-1] if j == den-1 else [0, 0]),
                  "exchange counts")
    return count


# Approximate roots only propose witnesses. All bracket decisions below use
# fixed-point interval enclosures and the concavity established in Section 5.
def initial_data(n, h):
    value = n*h/4-1
    t = (value + (value*value-1).sqrt()).ln()
    d0 = 2*(1+(-t).exp())
    return t, d0


def displacement(n, a, h, z):
    x = z
    dx, dh, dxx, dxh = map(Decimal, [1, 0, 0, 0])
    for _ in range(n):
        v = (-abs(x)).exp()
        sig = (1 if x >= 0 else v)/(1+v)
        force = a-n*sig
        slope = n*v/(1+v)**2
        first = 1-h*slope
        second = h*slope*(2*sig-1)
        dxx, dxh = first*dxx + second*dx*dx, first*dxh + (second*dh-slope)*dx
        dx, dh = first*dx, first*dh+force
        x += h*force
    return x-z, dx-1, dh, dxx, dxh


def newton(n, a, tol):
    h = Decimal(6)+2*Decimal(n).ln()
    for _ in range(6):
        t, d0 = initial_data(n, h)
        h -= (h-2*t-d0)/(1-d0/h)
    z = initial_data(n, h)[0]
    for _ in range(15):
        value, slope, param, curve, mixed = displacement(n, a, h, z)
        if max(abs(value), abs(slope)) < tol:
            return h, z
        det = slope*mixed-param*curve
        z += (param*slope-value*mixed)/det
        h += (value*curve-slope*slope)/det
    raise ArithmeticError("fold search")


def ceiling(x, y):
    return -((-x)//y)


def enclose_test(n, a, r, h, z, digits, above):
    # Coordinates and derivatives are integers measured in units of 10^-digits.
    unit = 10**digits
    def scaled(x):
        return int(x.scaleb(digits))

    hh, zz = scaled(h), scaled(z)
    eta = n*hh
    def tail(x):
        # The argument is exact (20 guard digits). Decimal.exp is correctly
        # rounded. For x >= 0, two units cover both rounding and truncation.
        check(x >= 0 and x < 10000*unit, "exponential domain")
        v = scaled(Decimal(-x).scaleb(-digits).exp())
        lower, upper = max(0, v-2), v+2
        check(upper < unit, "positive distance")
        # Both d and D increase in exp(-x) on (0,1).
        return (eta*lower//(unit+lower), ceiling(eta*upper, unit+upper),
                eta*lower*unit//(unit+lower)**2,
                ceiling(eta*upper*unit, (unit+upper)**2))

    # Enclose t by checking D(t)=2, then w and the two offsets.
    t = scaled(initial_data(n, h)[0])
    tl, tu = t-unit//10000, t+unit//10000
    dl, du = tail(tu), tail(tl)
    check(du[2] > 2*unit > dl[3] and hh >= 6*unit, "t bracket")
    check(hh-2*tu-du[1] > -unit//50 and hh-2*tl-dl[0] < unit//50, "fold band")
    check(-unit//4 < zz-tu and zz-tl < 45*unit//100, "positive phase")
    xlo = xhi = zz
    dlo = dhi = unit
    for i in range(n):
        if i == n-r:
            check(-unit//4 < -xhi-tu and -xlo-tl < 45*unit//100, "negative phase")
        if xlo > 0:
            far, near = tail(xhi), tail(xlo)
            xlo += (a-n)*hh + far[0]
            xhi += (a-n)*hh + near[1]
        else:
            check(xhi < 0, "phase sign")
            far, near = tail(-xlo), tail(-xhi)
            xlo += a*hh - near[1]
            xhi += a*hh - far[0]
        products = [v*w for v in (dlo, dhi) for w in (unit-near[3], unit-far[2])]
        dlo, dhi = min(products)//unit, ceiling(max(products), unit)
    if above:
        check(xlo > zz, "positive maximum")
    else:
        # Concavity bounds the maximum by the tangent on a domain of length < 1.
        check(xhi-zz + max(abs(dlo-unit), abs(dhi-unit)) < 0, "negative maximum")
    return hh


def fold_bracket(n, r, a, digits):
    radius = Decimal(1).scaleb(25-digits)
    h, z = newton(n, a, radius / 10000)
    # Recenter the lower test at a stationary point for a sharp tangent.
    low = h-radius
    _, slope, _, curve, _ = displacement(n, a, low, z)
    lo_h = enclose_test(n, a, r, low, z-slope/curve, digits, False)
    hi_h = enclose_test(n, a, r, h+radius, z, digits, True)
    check(lo_h < hi_h, "positive bracket width")
    return lo_h, hi_h


def check_folds():
    roots = pairs = 0
    for n in (*range(3, 21), 23, 31, 47):
        # Use deeper precision where pairs separate at a higher power.
        # This choice affects search speed only. Every enclosure and every
        # strict inequality is still checked at the resulting precision.
        reps = representatives(n)
        depth = max((comparison(n, x, y)[0] for x, y in combinations(reps, 2)), default=1)
        digits = 7*depth+45
        with localcontext() as ctx:
            ctx.prec = digits+20
            intervals = {rep: fold_bracket(n, *rep, digits) for rep in reps}
            roots += len(intervals)
            for left, right in combinations(intervals, 2):
                pairs += 1
                coeff = comparison(n, left, right)[-1]
                low, high = (left, right) if coeff > 0 else (right, left)
                check(intervals[low][1] < intervals[high][0], "threshold order")
    return roots, pairs


def threshold(n, a, digits):
    """Newton value of the last threshold E(a, n) and of h = E/n."""
    with localcontext() as ctx:
        ctx.prec = digits+20
        h, _ = newton(n, a, Decimal(1).scaleb(-digits))
        return n*h, h


def band_root(n):
    """The root h0 of w at the denominator n."""
    h = 6+2*Decimal(n).ln()
    for _ in range(12):
        t, d0 = initial_data(n, h)
        h -= (h-2*t-d0)/(1-d0/h)
    return h


def power(x):
    """Four significant digits as LaTeX."""
    mantissa, exponent = f"{x:.3e}".split("e")
    return rf"{mantissa}\cdot10^{{{int(exponent)}}}"


def table_order(out, n=13):
    """Thresholds at one denominator in increasing order."""
    with localcontext() as ctx:
        ctx.prec = 90
        found = {rep: threshold(n, rep[1], 70) for rep in representatives(n)}
        ranked = sorted(found, key=lambda rep: found[rep][0])
        rows = []
        for i, (r, a) in enumerate(ranked):
            cells = [str(a), str(n-a), str(r)]
            if i:
                last = ranked[i-1]
                left, right = sorted([last, (r, a)])
                j, _, _, coeff = comparison(n, left, right)
                check((coeff > 0) == (left == last), "order in the table")
                gap = found[(r, a)][0]-found[last][0]
                h = found[left][1]
                model = abs(coeff)*n*(-2-j*h).exp()
                cells += [str(j), str(coeff), power(gap), f"{gap/model:.3f}"]
            else:
                cells += ["--", "--", "--", "--"]
            rows.append(" & ".join(f"${c}$" if c != "--" else c
                                   for c in cells)+r" \\")
        out.emit_table("tab_order", "\n".join(rows))
        out.emit("order_first", found[ranked[0]][0], fmt=".6f")


def table_size(out):
    """Growth of the smallest threshold and of the first gap."""
    rows = []
    with localcontext() as ctx:
        ctx.prec = 60
        two = Decimal(2)
        for n in (10, 30, 100, 300, 1000, 3000):
            low, h = threshold(n, 1, 40)
            a = next(k for k in range(2, n) if gcd(k, n) == 1)
            high, h_high = threshold(n, a, 40)
            root = band_root(n)
            for value in (h, h_high):
                check(abs(value-root) < Decimal("7.22")*(-value).exp(),
                      "explicit enclosure")
            log = Decimal(n).ln()
            shift = h-2*low.ln()-(2-2*two.ln())
            ratio = (high-low)/(n*(-2-h).exp())
            rows.append(f"${n}$ & ${low:.3f}$ & ${low/(2*n*log):.3f}$ & "
                        f"${shift:.5f}$ & ${ratio:.3f}$"+r" \\")
    out.emit_table("tab_size", "\n".join(rows))


def locked(a, n, eta, burn=6000):
    """Floating-point test: both critical orbits settle on one n-cycle."""
    q, c = a/n, acosh(eta/2-1)

    def step(z):
        return z+eta*(q-1/(1+exp(-z)))

    orbits = []
    for z in (c, -c):
        for _ in range(burn):
            z = step(z)
        orbit = [z]
        for _ in range(n):
            orbit.append(step(orbit[-1]))
        if abs(orbit[n]-orbit[0]) > 1e-8:
            return False
        if any(abs(orbit[k]-orbit[0]) < 1e-4 for k in range(1, n)):
            return False
        orbits.append(sorted(orbit[:n]))
    return max(abs(x-y) for x, y in zip(*orbits)) < 1e-5


def scan(out):
    """Locked step sizes below the last threshold for the label 1/4."""
    last = threshold(4, 1, 30)[0]
    hits = [k for k in range(410, int(100*last)+1) if locked(1, 4, k/100)]
    check(hits == list(range(hits[0], hits[-1]+1)), "one window")
    out.emit("window_low", hits[0]/100, fmt=".2f")
    out.emit("window_high", hits[-1]/100, fmt=".2f")
    out.emit("quarter_threshold", last, fmt=".4f")
    out.emit("figure_threshold", threshold(5, 2, 30)[0], fmt=".5f")


def main():
    out = Emitter()
    check_bounds()
    check_comparison_bounds()
    out.check("decimal inequalities", True)
    out.emit("labels", check_indices())
    out.emit("pairs", check_pairs())
    roots, pairs = check_folds()
    out.emit("fold_brackets", roots)
    out.emit("fold_pairs", pairs)
    table_order(out)
    table_size(out)
    scan(out)
    out.save()


if __name__ == "__main__":
    main()
