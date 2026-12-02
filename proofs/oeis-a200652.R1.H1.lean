import OMAReductions.R_oeis_a200652_R1
import Mathlib

/-!
# Proof of `oeis-a200652.R1.H1`

`H1` is the finite range: for `433 < n <= 560` a twin pair `m`, `m + 2` sits in
`n(n+1) - 2 <= m < n(n+1) + 2n - 1`.
The witness table comes from an exhaustive search outside Lean (tmp/wit_batch20.py),
which is also the STEP 0 truth check: every case in the range is covered. Primality is
discharged by `norm_num`, which proves an 8-digit `Nat.Prime` in tens of milliseconds;
`decide` on the same proposition needs a recursion depth in the tens of thousands and
costs a 290-case file about 360 s against 4 s here. Cases the hypotheses exclude never
appear: `interval_cases` honours the bounds in the context. The theorem is top level for
the desk guard.
-/

theorem OMA.solution : OMA.R_oeis_a200652_R1.H1 := by
  intro n hn hgt
  interval_cases n
  · exact ⟨188831, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨189797, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨190577, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨191447, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨192317, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨193181, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨194069, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨195047, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨195929, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨196769, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨197597, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨198827, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨199487, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨200381, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨201209, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨202061, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨203207, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨203909, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨204791, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨205661, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨206639, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨207479, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨208391, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨209357, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨210317, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨211151, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨212207, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨213131, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨213947, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨215141, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨215981, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨216779, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨217907, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨218627, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨219647, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨220469, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨221399, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨222347, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨223337, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨224909, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨225161, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨226199, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨227111, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨228197, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨229247, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨229937, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨230939, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨232049, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨232961, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨233879, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨234809, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨235787, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨236699, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨237689, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨238727, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨239711, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨240881, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨241601, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨242729, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨243587, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨244637, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨245519, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨246611, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨247529, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨248639, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨249539, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨250499, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨251609, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨252827, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨253607, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨254729, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨255587, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨256577, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨257687, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨258611, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨259619, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨260807, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨261641, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨262739, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨263759, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨264791, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨265871, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨266837, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨267899, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨268841, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨270029, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨271127, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨271967, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨273059, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨274121, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨275129, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨276371, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨277259, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨278489, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨279479, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨280409, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨281429, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨282677, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨283571, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨284657, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨285707, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨287057, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨287849, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨288929, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨290021, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨291101, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨292181, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨293261, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨294311, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨295439, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨296507, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨297809, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨298679, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨300149, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨300929, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨301991, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨303089, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨304151, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨305351, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨306419, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨307631, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨308639, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨309779, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨310829, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨312029, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨313127, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨314159, by decide, by decide, by norm_num, by norm_num⟩
