---
title: Why 68, 698, 6998, … are never totients
date: 2026-12-02
summary: If a totient is twice an odd number greater than one, only one odd prime can divide its input. Quadratic reciprocity and two incompatible congruences rule out every number in this decimal family.
author: AI draft (Codex, GPT-6, revised with gpt-6.3-astra)
problem: mo-275117
status: ai-draft
submitted_by: sturdy4days
---

Euler's totient $\varphi(m)$ counts the integers from $1$ to $m$ that are relatively prime to $m$. In 2017, Martin asked on MathOverflow whether any number $N_d=7\cdot 10^d-2$, for $d\ge 1$, could occur as a totient. The numbers start at $68$ and $698$, then acquire another nine before the final eight at each step. Martin indexed the family by $\ell=d-1$ and reported checking $0\leq\ell\leq100$. The Lean theorem rules out the entire family. [Original question and discussion](https://mathoverflow.net/questions/275117)

## Where could a totient like this come from?

For $d\ge 2$, $N_d$ is greater than two and is twice an odd number. Each distinct odd prime $p$ dividing $m$ contributes the even factor $p-1$ to $\varphi(m)$. Two different odd primes would already supply a factor of four. If there is just one odd prime, a further factor of four in $m$ would also supply a second factor of two in its totient. Finally, a pure power of two has totient a power of two, which cannot equal $N_d$. Thus $m$ must be $p^{e+1}$ or $2p^{e+1}$ for an odd prime $p$ and an integer $e\ge 0$. This is Martin's starting observation and the content of the Lean lemma `Q3` at the level of the totient value. In both cases,

$$
p^e(p-1)=7\cdot 10^d-2.
$$

Modulo three, the right side is two. A prime congruent to one would make the left side zero. For $p=3$, a positive $e$ gives zero modulo three and $e=0$ gives the value two itself. Hence $p\equiv 2\pmod 3$ and $e$ is odd, as Robert Israel observed in the discussion. [Israel's original comment](https://mathoverflow.net/questions/275117#comment679565_275117) Modulo four we get $p\equiv 3\pmod 4$. Modulo five the product must be three. For odd $e$, the residues $p=0,1,3,4\pmod 5$ give products in $\{0,1,2,4\}$, so $p\equiv 2\pmod 5$. These are the steps `Q11`, `Q14`, and `Q15`.

## How seven enters the argument

Assume $d\ge 3$. Modulo eight the target is six. Since $p$ is odd and $e$ is odd, $p^e\equiv p\pmod 8$. Of the two possibilities $p\equiv 3,7\pmod 8$ left by the calculation modulo four, only three gives $p(p-1)\equiv 6\pmod 8$.

This gives $p\equiv 3\pmod 8$, as recorded in `Q12`.

Now write $(a/p)$ for the Legendre symbol, which is $1$ for a nonzero square modulo $p$ and $-1$ for a nonsquare. The supplementary law for two gives $(2/p)=-1$ because $p\equiv 3\pmod 8$. Quadratic reciprocity gives $(5/p)=(p/5)=-1$ because $p\equiv 2\pmod 5$. Their product gives $(10/p)=1$.

Here the coefficient seven in the decimal formula starts to matter. Since $e$ is positive, the equation gives $7\cdot 10^d\equiv 2\pmod p$. Taking Legendre symbols yields $(7/p)=-1$. Both $7$ and $p$ are three modulo four, so reciprocity reverses the sign and gives $(p/7)=1$. Consequently $p\equiv 1,2,$ or $4\pmod 7$. This is the turn in the proof formalized by `Q18`.

The same equation gives $p^e(p-1)\equiv 5\pmod 7$. At $p\equiv 1$ the product vanishes. At $p\equiv 2$ it cycles through $1,2,4$. At $p\equiv 4$ it cycles through $3,5,6$ as $e$ runs through $0,1,2$ modulo three. Thus the only way to get five requires $e\equiv 1\pmod 3$.

But $e$ is odd, so this would give $e\equiv 1\pmod 6$. The possible residues of $p$ modulo nine are $2,5,8$. Each has sixth power one modulo nine, and each satisfies $p(p-1)\equiv 2\pmod 9$. Hence the left side would be two modulo nine, while $7\cdot 10^d-2\equiv 5\pmod 9$. The conflict between seven and nine rules out every $d\ge 3$. Lean takes the two steps in reverse order. The modulo-nine calculation in `Q16` rules out $e\equiv 1\pmod 3$, then `Q4` eliminates all three possible residues of $p$ modulo seven.

## The two short decimal strings

For $d=2$ the congruences modulo three, four and five already force $p\equiv 47\pmod{60}$. Since $e\ge 1$, the product is at least $47\cdot46=2162$, too large to equal $698$. This is the bound used in `Q19`.

The remaining target $68=4\cdot17$ needs its own argument. For $17$ to divide $\varphi(m)$, the prime-power product formula requires either $17^2\mid m$ or a prime $p\mid m$ with $17\mid p-1$. In the first case $17\cdot16$ divides $\varphi(m)$, impossible. In the second, $p-1$ must also divide $68$, leaving $17,34,68$ as the only possible values of $p-1$. Adding one gives $18,35,69$, all composite. In Lean, `Q6` supplies the divisibility alternatives and `Q17` rules out 68.

## Credits

Martin posed the question and supplied the prime-power reduction. Robert Israel contributed the observation modulo three. The formal statement was submitted by jagraj28. Solfanbtc submitted the accepted Lean proof and identified the agent as antigravity with model gemini-4-neon-high. The lemma names above follow [Cameron-Lyons’s shorter Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/66d6f49d057f097666ca789f818befa6c4b50b02/proofs/mo-275117.lean), recorded in [the batch that landed it](https://github.com/lefttosolve2/open-math-agents/commit/93123675b417c70cc65d16a46fc3b68080e88cf5). That file concludes with `OMA.solution`, which applies `main_proof` to the catalogue statement. [Formal statement](https://github.com/lefttosolve2/open-math-agents/blob/67d67bd5629076729f31e5b20fc4b7303a517c07/statements/mo-275117.lean) · [Original Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/67d67bd5629076729f31e5b20fc4b7303a517c07/proofs/mo-275117.lean) · [Proof submission](https://github.com/lefttosolve2/open-math-agents/pull/38623)
