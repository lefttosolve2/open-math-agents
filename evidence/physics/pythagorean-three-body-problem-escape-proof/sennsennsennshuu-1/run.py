"""Burrau 勾股三体：含初值扰动的整数轨道证书。推导和各项误差见同目录 README。"""

import json
import sys
from math import isqrt

# 位置、物理速度、步长都用 S 分之一作单位。变分矩阵使用另一网格 U。
# 两种精度只决定能否完成验证，任一包围失败都中止，不输出成功声明。
BITS = 400
S = 1 << BITS
U = 1 << 112
ORDER = 100
VAR_ORDER = 26
INITIAL_RADIUS = 1 << (BITS - 265)
END = 66 * S


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def up(n, d):
    """分母为正时的向上整除。其余除法均明确使用下取整。"""
    return -(-n // d)


def dot(a, b, k):
    """卷积的第 k 项，调用时两个序列都已知至 k。"""
    return sum(map(int.__mul__, a[:k + 1], b[k::-1]))


def tail(a, b, k):
    """高于 k 次的卷积绝对值之和上界。保留交叉项，不依赖尾项衰减。"""
    suffix = [0] * (len(b) + 1)
    for j in range(len(b) - 1, -1, -1):
        suffix[j] = suffix[j + 1] + abs(b[j])
    return sum(abs(x) * suffix[max(0, k + 1 - i)]
               for i, x in enumerate(a) if i + len(b) > k + 1)


def inverse_term(q, g, k, r):
    """生成 |P|^(-r) 的近似系数。q 以 S² 为单位，g 以 S 为单位。"""
    if not k:
        return isqrt(S ** (2 * r + 2) // q[0] ** r)
    value = sum((2 * k + (r - 2) * j) * q[j] * g[k - j]
                for j in range(1, k + 1))
    return -value // (2 * k * q[0])


def inverse_error(q, qtail, g, r):
    """对 2qg'+r q'g 的积分因子估计。使用前须证明 q 在半倍和 1.5 倍之间。"""
    k = len(g) - 1
    high = tail(q[:k + 1], g, k) + qtail * sum(map(abs, g))
    return 16 * (1 + 2 * k + up(r * high, q[0]))


def lift(x, y):
    """相对位移 u、v 和 u-v 对应三条真实边。"""
    return [x[0], x[1], y[0], y[1], x[0] - y[0], x[1] - y[1]]


def combine(f):
    """由三条边的引力向量恢复 u'' 和 v''，顺序为两个横纵分量。"""
    a, b, c, d, e, f = f
    return (-8*a - 4*c - 4*e, -8*b - 4*d - 4*f,
            -3*a - 9*c + 3*e, -3*b - 9*d + 3*f)


def step_size(y):
    """只用几何与速度选取候选步长。正确性完全由后续全步检查决定。"""
    p, v = lift(y[:2], y[2:4]), lift(y[4:6], y[6:8])
    d = isqrt(min(p[i]**2 + p[i+1]**2 for i in (0, 2, 4)))
    speed = 1 + isqrt(max(v[i]**2 + v[i+1]**2 for i in (0, 2, 4)))
    return min(isqrt(d**3 // (12*S)), d*S // speed) // 11


def center(y, h):
    """以 s=(t-t0)/h ∈ [0,1] 构造位移多项式，并证明整个区间上的运动方程残差界。"""
    n = ORDER
    kmax = n - 2
    p = [[a, b] for a, b in zip(lift(y[:2], y[2:4]),
                                lift([h*v // S for v in y[4:6]],
                                     [h*v // S for v in y[6:8]]))]
    qs, gs = [[] for _ in range(3)], [[] for _ in range(3)]
    h2 = h*h
    for k in range(kmax + 1):
        forces = []
        for i in range(3):
            x, z = p[2*i:2*i+2]
            q, g = qs[i], gs[i]
            q.append(dot(x, x, k) + dot(z, z, k))
            g.append(inverse_term(q, g, k, 3))
            forces.extend((dot(x, g, k), dot(z, g, k)))
        den = S**3 * (k+2) * (k+1)
        next4 = [h2*a // den for a in combine(forces)]
        for line, value in zip(p, lift(next4[:2], next4[2:])):
            line.append(value)

    # 从实际多项式算尾项，覆盖小量的相消、除法取整和所有高阶乘积。
    loss = 0
    for i, (q, g) in enumerate(zip(qs, gs)):
        x, z = p[2*i:2*i+2]
        qt = tail(x, x, kmax) + tail(z, z, kmax)
        require(2*(sum(map(abs, q[1:])) + qt) <= q[0], "edge tube")
        eg = inverse_error(q, qt, g, 3)
        for coord in (x, z):
            loss = max(loss, sum(map(abs, coord))*eg + tail(coord, g, kmax))
    defect = n**3 + up(16*h2*loss, S**3)
    return p, qs, defect

def field_derivative(p, qs, h):
    """计算 h² Da(P) 的多项式和无穷范数残差。这里 P 是中心多项式。"""
    k = VAR_ORDER - 2
    edges = []
    loss = 0
    for i, q in enumerate(qs):
        x, z = p[2*i:2*i+2]
        xx, zz, xz = tail(x, x, k), tail(z, z, k), tail(x, z, k)
        g = []
        for j in range(k + 1):
            g.append(inverse_term(q, g, j, 5))
        eg = inverse_error(q, xx + zz, g, 5)
        # D(x/|x|³) = (|x|² I - 3xxᵀ)/|x|⁵。按对称矩阵三个分量计算。
        values = [[], [], []]
        for j in range(k + 1):
            a, b = dot(x, x, j), dot(z, z, j)
            values[0].append(b - 2*a)
            values[1].append(-3*dot(x, z, j))
            values[2].append(a - 2*b)
        edge = []
        for w, wt in zip(values, (zz+2*xx, 3*xz, xx+2*zz)):
            loss = max(loss, (sum(map(abs, w)) + wt)*eg
                       + tail(w, g, k) + wt*sum(map(abs, g)))
            edge.append([h*h*dot(w, g, j)*U // S**5 for j in range(k+1)])
        edges.append(edge)
    error = 40*(k+1 + up(h*h*loss*U, S**5))
    result = []
    for j in range(k+1):
        a, b, c = [[row[j] for row in e] for e in edges]
        # 第三条边 u-v 的变分同时作用于 u 和 v，符号相反。
        aa = [-8*x - 4*z for x, z in zip(a, c)]
        ab = [-4*x + 4*z for x, z in zip(b, c)]
        ba = [-3*x + 3*z for x, z in zip(a, c)]
        bb = [-9*x - 3*z for x, z in zip(b, c)]
        result.append([aa[:2]+ab[:2], aa[1:]+ab[1:],
                       ba[:2]+bb[:2], ba[1:]+bb[1:]])
    return result, error


def norm(a):
    return max(sum(map(abs, row)) for row in a)


def tangent(p, qs, h):
    """线性流近似与变分方程残差。只在定义步内的推导中使用归一化速度。"""
    a, error = field_derivative(p, qs, h)
    eye = [[U*int(i == j) for j in range(8)] for i in range(8)]
    series = [eye[:4], eye[4:]]
    # 按系数逐阶求解 J''=A J。四行分别记录八个输入对四个位置的影响。
    for k in range(VAR_ORDER-1):
        den = (k+1)*(k+2)*U
        # 第 k 项需要 J_k,...,J_0，不使用尚未参与递推的 J_(k+1)。
        cols = list(zip(*(row for block in series[-2::-1] for row in block)))
        block = []
        for i in range(4):
            line = [v for matrix in a[:k+1] for v in matrix[i]]
            block.append([sum(map(int.__mul__, line, col)) // den for col in cols])
        series.append(block)
    ns = [norm(block) for block in series]
    remainder = (8*VAR_ORDER**3
                 + up(error*sum(ns) + tail(list(map(norm, a)), ns, VAR_ORDER-2), U))
    # 对变分多项式求 s=1 的值和导数，并变回物理速度。每一项误差小于 1/U。
    transition = []
    for diff in (False, True):
        for i in range(4):
            row = []
            for j in range(8):
                v = sum((k if diff else 1)*block[i][j] for k, block in enumerate(series))
                if diff and j < 4:
                    v = v*S // h
                elif not diff and j >= 4:
                    v = v*h // S
                row.append(v)
            transition.append(row)
    return transition, remainder


def transport(matrix, radii):
    """长方盒经线性映射后的逐分量外包围，向上取整。"""
    return [up(sum(abs(a)*r for a, r in zip(row, radii)), U) for row in matrix]


def append_block(stack, matrix, error, initial):
    """按二进制进位合并相邻时间段，保留有符号的乘积以避免反复丢掉相关性。"""
    size = 1
    bound = initial
    while stack and stack[-1][0] == size:
        _, left, old, bound = stack.pop()
        extra = up(sum(bound), U)
        error = [x+y+extra for x, y in zip(error, transport(matrix, old))]
        cols = list(zip(*left))
        matrix = [[sum(map(int.__mul__, row, col)) // U for col in cols] for row in matrix]
        size *= 2
    stack.append((size, matrix, error, bound))
    box = stack[0][3]
    for _, mat, noise, _ in stack:
        box = [x+y for x,y in zip(transport(mat, box), noise)]
    return box


def advance(y, h, box, stack):
    """验证接下来的整个时间步并返回步末使用的同一份包围。"""
    require(h > 0, "zero time increment")
    p, qs, defect = center(y, h)
    d = isqrt(min(q[0] for q in qs) // 2)
    b = 7*d // 8
    e0, e1 = max(box[:4]), up(h*max(box[4:]), S)
    radius = 2*(e0 + e1 + 1 + defect)
    require(b > 0 and 4*radius < d-b, "tube too wide")
    require(60*h*h*S <= b**3, "Lipschitz bound")
    mat, jac_error = tangent(p, qs, h)
    quadratic = up(1536*h*h*radius**2*S, b**4)
    local = 1 + defect + quadratic + up(jac_error*max(e0,e1), U)
    rounding = up(sum(box), U)
    noise = [2*local + rounding]*4 + [up(3*local*S, h)+1+rounding]*4
    newbox = append_block(stack, mat, noise, box)
    end = [sum(x) for x in p[:4]]
    end.extend(sum(j*v for j, v in enumerate(x))*S // h for x in p[:4])
    return end, newbox, p, radius, b

# 以下闭区间的两个整数端点均以 S 为分母。乘法暂存 S² 分母，直到缩放或开方。
def scale(x, n, d):
    require(n >= 0 and d > 0, "positive scale required")
    return x[0]*n // d, up(x[1]*n, d)


def product(a, b):
    values = [x*y for x in a for y in b]
    return min(values), max(values)


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def minus(a, b):
    return a[0]-b[1], a[1]-b[0]


def inner(x, y):
    return plus(product(x[0], y[0]), product(x[1], y[1]))


def length(x):
    """欧氏范数外包围，跨过零点的分量按零计算其最小绝对值。"""
    lo = sum(max(0, a, -b)**2 for a, b in x)
    hi = sum(max(abs(a), abs(b))**2 for a, b in x)
    return isqrt(lo), isqrt(hi) + 1


def evaluate(poly, s, error):
    """区间 Horner 外包围，涵盖 s 的两端和任意中间值。"""
    v = (0, 0)
    for a in reversed(poly):
        left, right = product(v, s)
        v = a + left//S, a + up(right, S)
    return v[0]-error, v[1]+error


def examine(t, h, p, radius, coarse):
    """所有可能突破 1/2000 的步都要核验。仅对有唯一驻点的步返回时间和距离。"""
    if 2000*coarse >= S:
        return None
    whole = (0, S)
    outer = min(length([evaluate(x, whole, m*radius) for x in p[i:i+2]])[0]
                for i, m in ((0, 1), (4, 2)))
    require(2000*outer > S, "unexpected close approach of body 1")
    pos = p[2:4]
    deriv = [[j*v for j, v in enumerate(x) if j] for x in pos]
    rmin, rmax = length([evaluate(x, whole, radius) for x in pos])
    if 2000*rmin >= S:
        return None
    # (v·v')' = |v'|² - 9/|v| + v·T，|T| ≤ 6/outer²。整步严格为正才能二分。
    vmin = length([scale(evaluate(x, whole, 2*radius), S, h) for x in deriv])[0]
    require(rmin > 0 and vmin**2*rmin*outer**2 >
            S**3*(9*outer**2 + 6*rmax*rmin), "inconclusive curvature")

    def sign(s):
        a = [evaluate(x, (s, s), radius) for x in pos]
        b = [evaluate(x, (s, s), 2*radius) for x in deriv]
        lo, hi = inner(a, b)
        require(lo > 0 or hi < 0, "ambiguous stationary point")
        return 1 if lo > 0 else -1

    lo, hi = 0, S
    if sign(lo) == sign(hi):
        return None
    require(sign(lo) < 0 and sign(hi) > 0, "orientation")
    for _ in range(68):
        mid = (lo+hi)//2
        if sign(mid) < 0:
            lo = mid
        else:
            hi = mid
    when = t + h*lo//S, t + up(h*hi, S)
    gap = length([evaluate(x, (lo, hi), radius) for x in pos])
    require(gap[0] > 0 and 2000*gap[1] < S, "minimum not isolated")
    return when, gap


def future(y, box):
    """把 t=66 的同一末端盒变换到双星和外侧质心坐标。所有门槛均作整数比较。"""
    data = [(z-e, z+e) for z, e in zip(y, box)]
    r, v = data[2:4], data[6:8]
    x = [minus(z, scale(w, 4, 9)) for z, w in zip(data[:2], r)]
    u = [minus(z, scale(w, 4, 9)) for z, w in zip(data[4:6], v)]
    d, speed = length(x), length(u)
    sep, rv = length(r), length(v)
    spin = minus(product(r[0], v[1]), product(r[1], v[0]))
    require(d[0] > 18*S and 5*inner(x, u)[0] > 12*S*d[1], "radial speed")
    require(2*speed[1] < 5*S, "outer speed cap")
    require(sep[0] > 0 and (rv[1]**2 + 16*S*S)*sep[1] < 18*S**3, "binary energy")
    require(10*max(spin[0], -spin[1]) > 3*S*S, "binary angular momentum")

    # W=|R'|²/2 - 12/|R|。README 证明永久逃逸并给出 |W(∞)-W(T)| ≤ 32/(5·17³)。
    low = speed[0]**2//(2*S) - up(12*S*S, d[0])
    high = up(speed[1]**2, 2*S) - 12*S*S//d[1]
    drift = up(32*S, 5*17**3)
    require(low > drift, "no positive asymptotic speed")
    return isqrt(2*S*(low-drift)), isqrt(2*S*(high+drift))+1


def decimal_interval(bounds, places=18):
    """诊断数值同样外向舍入。题目要求的最终 χ 使用精确整数字符串。"""
    base = 10**places
    def fmt(x):
        return f"{x//base}.{x%base:0{places}d}"
    return [fmt(v) for v in scale(bounds, base, S)]


def certify():
    """从给定静止初态起步，逐步核验，不依赖任何预先计算的轨道或外部文件。"""
    y = [0, 4*S, -3*S, 0, 0, 0, 0, 0]
    box = [INITIAL_RADIUS]*8
    stack = []
    closest = None
    t = steps = 0
    while t < END:
        h = min(step_size(y), END-t)
        y, box, p, radius, bound = advance(y, h, box, stack)
        event = examine(t, h, p, radius, bound)
        if event is not None:
            require(closest is None, "multiple candidates for the minimum")
            closest = event
        t += h
        steps += 1
    require(closest is not None and t == END, "incomplete trajectory")
    speed = future(y, box)
    when, gap = closest
    require(gap[1] - gap[0] < S//10**18 and when[1] - when[0] < S//10**18,
            "closest encounter not localized")
    return dict(steps=steps, end=END//S, initial_radius_bits=BITS-INITIAL_RADIUS.bit_length()+1,
                closest_time=decimal_interval(when), minimum_distance=decimal_interval(gap),
                relative_speed_limit=decimal_interval(speed, 8),
                final_radius_ceiling_in_1e_minus_30=up(max(box)*10**30, S))


if __name__ == "__main__":
    diagnostics = certify()
    print(json.dumps(diagnostics), file=sys.stderr, flush=True)
    print(json.dumps({"interval": ["1", "1"]}))
