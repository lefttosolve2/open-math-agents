import OMAReductions.R_oeis_a392116_R1_H1_R1_H2_R1

/-!
# Step `oeis-a392116.R1.H1.R1.H2.R1.H1`: exact prime gaps `10k` for `19 ≤ k ≤ 250`

For each `k ∈ [19, 250]`, we give an explicit prime `p` (from the Prime Gap List Project,
`9` to `40` decimal digits) such that `p` and `p + 10 * k` are prime and every integer
strictly between `p` and `p + 10 * k` is composite:
* Endpoint primality is verified by Lucas (Pratt) certificate chains (`lucas_primality`),
  with base-16 modular exponentiation `powMod` and small-prime trial division `sp` below `10^6`.
* Interior compositeness for even offsets `p + 2 * i` (`1 ≤ i < 5 * k`) is verified by a
  bitmask sieve over odd primes `< 1250`, explicit odd divisor witnesses, and base-2 Fermat
  tests on the remaining offsets extracted via a bit-index lookup table.
* Odd offsets `p + (2 * i + 1)` are even and `> 2`, hence composite.
The range `[19, 250]` is split into 16 balanced contiguous chunks, each checked by `decide +kernel`.
-/

namespace OMA.P_oeis_a392116_19_250

/-- Base-16 modular exponentiation: `powMod v f b e = b ^ e % v` whenever `e < 16 ^ f`. -/
private def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e =>
    if e = 0 then 1 % v
    else (powMod v f b (e / 16)) ^ 16 * b ^ (e % 16) % v

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 16 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    unfold powMod
    by_cases h0 : e = 0
    · subst h0
      rw [if_pos rfl, pow_zero]
    · rw [if_neg h0]
      have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
      rw [powMod_eq v f b (e / 16) hlt]
      conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- Trial division by odd integers `d, d + 2, ...` up to `√q`. -/
private def noDiv (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d =>
    if q < d * d then true
    else if q % d = 0 then false
    else noDiv q f (d + 2)

private theorem noDiv_ok (q : ℕ) : ∀ (f d : ℕ), d % 2 = 1 → noDiv q f d = true →
    ∀ m : ℕ, d ≤ m → m % 2 = 1 → m * m ≤ q → ¬ m ∣ q := by
  intro f
  induction f with
  | zero =>
    intro d _ h
    simp [noDiv] at h
  | succ f ih =>
    intro d hd h m hdm hm hmq hmd
    unfold noDiv at h
    by_cases hlt : q < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hlt] at h
      by_cases hmod : q % d = 0
      · rw [if_pos hmod] at h
        exact Bool.false_ne_true h
      · rw [if_neg hmod] at h
        have hne : m ≠ d := fun heq => hmod (heq ▸ Nat.mod_eq_zero_of_dvd hmd)
        exact ih (d + 2) (by omega) h m (by omega) hm hmq hmd

/-- Primality test for small integers `< 10^6`. -/
private def sp (q : ℕ) : Bool :=
  q == 2 || (q % 2 == 1 && Nat.blt 1 q && noDiv q 500 3)

private theorem sp_ok (q : ℕ) (h : sp q = true) : q.Prime := by
  simp only [sp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  rcases h with rfl | ⟨⟨hodd, h1⟩, hnd⟩
  · exact Nat.prime_two
  · refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m h2 hm hd => ?_⟩
    have hmq : m * m ≤ q := Nat.le_sqrt.1 hm
    by_cases hm2 : m % 2 = 0
    · have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm2
      have h2q : 2 ∣ q := dvd_trans h2m hd
      have : q % 2 = 0 := Nat.mod_eq_zero_of_dvd h2q
      omega
    · exact noDiv_ok q 500 3 (by decide) hnd m (by omega) (by omega) hmq hd

/-- Check `a ^ ((p - 1) / q) % p ≠ 1` for each `q` in a sorted list `L`, skipping adjacent duplicates. -/
private def checkPow (p a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, q :: t => (q == prev || powMod p 34 a ((p - 1) / q) != 1) && checkPow p a q t

private theorem checkPow_ok (p a : ℕ) : ∀ (L : List ℕ) (prev : ℕ),
    (prev = 0 ∨ powMod p 34 a ((p - 1) / prev) ≠ 1) →
    checkPow p a prev L = true →
    ∀ q ∈ L, q ≠ 0 → powMod p 34 a ((p - 1) / q) ≠ 1
  | [], _, _, _, _, hmem, _ => by cases hmem
  | r :: t, prev, hprev, hc, q, hmem, hq0 => by
    simp only [checkPow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    have hr : r = 0 ∨ powMod p 34 a ((p - 1) / r) ≠ 1 := by
      rcases hc.1 with rfl | hne
      · exact hprev
      · exact Or.inr hne
    rcases List.mem_cons.mp hmem with rfl | ht
    · rcases hr with rfl | hne
      · exact absurd rfl hq0
      · exact hne
    · exact checkPow_ok p a t r hr hc.2 q ht hq0

/-- Single-node Lucas primality certificate for `p < 16 ^ 34`. -/
private def cert (p a : ℕ) (L : List ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p (16 ^ 34) && (p - 1 == L.prod) &&
    (powMod p 34 a (p - 1) == 1) && checkPow p a 0 L

private theorem prime_of_cert (p a : ℕ) (L : List ℕ) (hc : cert p a L = true)
    (hL : ∀ q ∈ L, q.Prime) : p.Prime := by
  simp only [cert, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hp, hlt⟩, hprod⟩, hfull⟩, hcp⟩ := hc
  have hfuel : ∀ e, e ≤ p - 1 → powMod p 34 a e = a ^ e % p := fun e he =>
    powMod_eq p 34 a e (by omega)
  have hcast : ∀ e, (a : ZMod p) ^ e = ((a ^ e % p : ℕ) : ZMod p) := by
    intro e
    rw [ZMod.natCast_mod, Nat.cast_pow]
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [hcast, ← hfuel _ le_rfl, hfull, Nat.cast_one]
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have h1 := checkPow_ok p a L 0 (Or.inl rfl) hcp q hx (by have := hq.pos; omega)
    have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
    rw [hcast, ← hfuel _ hle] at h
    have hmodlt : powMod p 34 a ((p - 1) / q) < p := by
      rw [hfuel _ hle]
      exact Nat.mod_lt _ (by omega)
    have h2 := (ZMod.natCast_eq_natCast_iff' (powMod p 34 a ((p - 1) / q)) 1 p).mp
      (by rw [h, Nat.cast_one])
    rw [Nat.mod_eq_of_lt hmodlt, Nat.mod_eq_of_lt hp] at h2
    exact h1 h2

/-- Verify a DFS post-order Lucas certificate chain. -/
private def chain : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | k, (p, a, L) :: cs =>
    L.all (fun q => (Nat.blt q 1000000 && sp q) || k.contains q) &&
      cert p a L && chain (p :: k) cs

private theorem chain_sound (cs : List (ℕ × ℕ × List ℕ)) : ∀ k, chain k cs = true →
    (∀ q ∈ k, q.Prime) → ∀ p ∈ cs.map (·.1) ++ k, p.Prime := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨p, a, L⟩ := c
    intro k h hk
    simp only [chain, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    have hp := prime_of_cert p a L h.1.2 fun q hq =>
      (h.1.1 q hq).elim (fun hsp => sp_ok q hsp.2) (hk q)
    have hrest := ih (p :: k) h.2 (by simpa [hp] using hk)
    intro q hq
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hq hrest ⊢
    rcases hq with rfl | hq | hq
    · exact hp
    · exact hrest q (Or.inl hq)
    · exact hrest q (Or.inr (Or.inr hq))

/-- Bitmask with bits set at `0, q, 2*q, ..., (2^n - 1)*q`. -/
private def strideMask (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let v := strideMask q n
    v ||| (v <<< (q * 2 ^ n))

private theorem testBit_strideMask (q : ℕ) : ∀ (n i : ℕ),
    (strideMask q n).testBit i = true → q ∣ i
  | 0, i, h => by
    change (2 ^ 1 - 1).testBit i = true at h
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    have hi : i = 0 := by omega
    rw [hi]
    exact dvd_zero q
  | n + 1, i, h => by
    simp only [strideMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact testBit_strideMask q n i h1
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have hdvd : q ∣ i - q * 2 ^ n := testBit_strideMask q n (i - q * 2 ^ n) h2.2
      have hq : q ∣ q * 2 ^ n := dvd_mul_right q (2 ^ n)
      have heq : i - q * 2 ^ n + q * 2 ^ n = i := Nat.sub_add_cancel h2.1
      rw [← heq]
      exact dvd_add hdvd hq

/-- Smallest `r < d` with `d ∣ p + 2 * r`, for odd `d`. -/
private def firstHit (p d : ℕ) : ℕ :=
  ((d - p % d) % d * ((d + 1) / 2)) % d

private theorem dvd_of_firstHit (p d : ℕ) (hd : d % 2 = 1) : d ∣ p + 2 * firstHit p d := by
  have hd0 : 0 < d := by omega
  have hlt : p % d < d := Nat.mod_lt p hd0
  refine Nat.dvd_of_mod_eq_zero ?_
  unfold firstHit
  set a := d - p % d
  set b := (d + 1) / 2
  have h2 : 2 * b = d + 1 := by dsimp only [b]; omega
  have hsub : p % d + a = d := Nat.add_sub_of_le (le_of_lt hlt)
  have hma : (a % d * b) % d = (a * b) % d :=
    calc (a % d * b) % d
        = (a % d % d * (b % d)) % d := Nat.mul_mod _ _ _
      _ = (a % d * (b % d)) % d := by rw [Nat.mod_mod]
      _ = (a * b) % d := (Nat.mul_mod _ _ _).symm
  have hmb : (2 * ((a % d * b) % d)) % d = (2 * (a * b)) % d :=
    calc (2 * ((a % d * b) % d)) % d
        = (2 * ((a * b) % d)) % d := by rw [hma]
      _ = (2 % d * ((a * b) % d % d)) % d := Nat.mul_mod _ _ _
      _ = (2 % d * ((a * b) % d)) % d := by rw [Nat.mod_mod]
      _ = (2 * (a * b)) % d := (Nat.mul_mod _ _ _).symm
  have hmc : (p + 2 * ((a % d * b) % d)) % d = (p % d + 2 * (a * b)) % d :=
    calc (p + 2 * ((a % d * b) % d)) % d
        = (p % d + (2 * ((a % d * b) % d)) % d) % d := Nat.add_mod _ _ _
      _ = (p % d + (2 * (a * b)) % d) % d := by rw [hmb]
      _ = (p % d % d + (2 * (a * b)) % d) % d := by rw [Nat.mod_mod]
      _ = (p % d + 2 * (a * b)) % d := (Nat.add_mod _ _ _).symm
  have hmul : p % d + 2 * (a * b) = d * (a + 1) :=
    calc p % d + 2 * (a * b)
        = p % d + a * (2 * b) := by ring
      _ = p % d + a * (d + 1) := by rw [h2]
      _ = (p % d + a) + d * a := by ring
      _ = d + d * a := by rw [hsub]
      _ = d * (a + 1) := by ring
  rw [hmc, hmul]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_right d (a + 1))

private theorem not_prime_of_mask_shift (p q n i : ℕ) (hq1 : 1 < q) (hqp : q < p) (hqo : q % 2 = 1)
    (hbit : ((strideMask q n) <<< firstHit p q).testBit i = true) : ¬ (p + 2 * i).Prime := by
  rw [Nat.testBit_shiftLeft] at hbit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
  have hd1 : q ∣ p + 2 * firstHit p q := dvd_of_firstHit p q hqo
  have hd2 : q ∣ i - firstHit p q := testBit_strideMask q n (i - firstHit p q) hbit.2
  have hd3 : q ∣ p + 2 * i := by
    have heq : p + 2 * firstHit p q + 2 * (i - firstHit p q) = p + 2 * i := by omega
    rw [← heq]
    exact dvd_add hd1 (dvd_mul_of_dvd_right hd2 2)
  intro hpr
  rcases (Nat.dvd_prime hpr).mp hd3 with h | h <;> omega

private def applySmall (p : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], mask => mask
  | (q, n) :: t, mask => applySmall p t (mask ||| ((strideMask q n) <<< firstHit p q))

private theorem applySmall_sound (p : ℕ) : ∀ (qs : List (ℕ × ℕ)) (mask i : ℕ),
    (∀ qn ∈ qs, qn.1 % 2 = 1 ∧ 1 < qn.1 ∧ qn.1 < p) →
    (mask.testBit i = true → ¬ (p + 2 * i).Prime) →
    (applySmall p qs mask).testBit i = true → ¬ (p + 2 * i).Prime
  | [], mask, i, _, hm, hbit => hm hbit
  | (q, n) :: t, mask, i, hqs, hm, hbit => by
    dsimp only [applySmall] at hbit
    have hq := hqs (q, n) List.mem_cons_self
    have ht : ∀ qn ∈ t, qn.1 % 2 = 1 ∧ 1 < qn.1 ∧ qn.1 < p :=
      fun qn h => hqs qn (List.mem_cons_of_mem _ h)
    refine applySmall_sound p t (mask ||| ((strideMask q n) <<< firstHit p q)) i ht ?_ hbit
    intro hnew
    rw [Nat.testBit_or, Bool.or_eq_true] at hnew
    rcases hnew with h1 | h2
    · exact hm h1
    · exact not_prime_of_mask_shift p q n i hq.2.1 hq.2.2 hq.1 h2

private def applyDivs (p : ℕ) : List ℕ → ℕ → ℕ
  | [], mask => mask
  | d :: t, mask =>
    if d % 2 == 1 && Nat.blt 1 d && Nat.blt d p then
      applyDivs p t (mask ||| ((1 : ℕ) <<< firstHit p d))
    else applyDivs p t mask

private theorem applyDivs_sound (p : ℕ) : ∀ (ds : List ℕ) (mask i : ℕ),
    (mask.testBit i = true → ¬ (p + 2 * i).Prime) →
    (applyDivs p ds mask).testBit i = true → ¬ (p + 2 * i).Prime
  | [], mask, i, hm, hbit => hm hbit
  | d :: t, mask, i, hm, hbit => by
    unfold applyDivs at hbit
    by_cases hc : (d % 2 == 1 && Nat.blt 1 d && Nat.blt d p) = true
    · rw [if_pos hc] at hbit
      refine applyDivs_sound p t (mask ||| ((1 : ℕ) <<< firstHit p d)) i ?_ hbit
      intro hnew
      rw [Nat.testBit_or, Bool.or_eq_true] at hnew
      rcases hnew with h1 | h2
      · exact hm h1
      · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
        exact not_prime_of_mask_shift p d 0 i hc.1.2 hc.2 hc.1.1 h2
    · rw [if_neg hc] at hbit
      exact applyDivs_sound p t mask i hm hbit

/-- Lookup table for `bitIndex` on bit positions `0 ≤ a < 1250` via `2^a % 1259`. -/
private def bitTable : ℕ :=
  0x9d53b1d34eeb04ea36b4f04c56120a3aa0c9b621f4f2a0c99158586b25059f33acc341988f6dabb11037e4f45a1423b726736cacc7a588331653d34185f4fa4a83af185871e1068344482566dc2d9768004426ddbfa274f61f8b4c8950a545dc29b268e666e26b2b4c023dabd58b35c6694d596b3dea24a41a6c0bf1283eab72549a43b12e6310c661eb4cf101e06ac54693ad12205d2bc396de1bc5ba3f5dcf600037944467cdc02a700d65141bd4f8cc43f9942d493a450db50cfb0a91477730194e4b126ace1cd3bf9ba845364532b64fd80bca8f91155f02f58cba66c17a19c6d0a72fd598b65680147aad5925c0341d108d8b532fe608949153ec0f56ea18954614d2b853b23fe5d4c68c64b063b94620f9d6a3e23c64600f8af06c3b58b40c1a67e5d741f1251d00c2f74b01021d35e6e0724380bf170b812025e5de7a1ec80a00086dbd4a4446ae4d04353732b415bff7022adad4a0452620df22d4fb345990e71006a0cab222d64752790e916e206e18c50e219f6aa22a6770a423a774d3a03c3053a40a591c226ca459cc177372f5e00469bc0910949a4db3262a2312b880ca0107605199e5c928fa3d22327357e4bc1828158ec2d751669b2328bdc5f19e2d0da87c29ee5d7f4d559a6b96d4b75a2c4c0a86d7ac675abb2f498faa0233641e4f621ae7364b5daa4403000ecc18fd254f948b0eb3ef1c81f1c75bc7990cab79562a4c34cf34c46dc30843b4d308028f97608a63a018c83c896b091902c9ca9ac62266df413b5aa0e5f1c703c829c8cb4a0403c05819906e294770a362ec6606b641a8c6cfd2ad75f03e10326126d9a3aa960323597c38f4b2c7420c5a8767f1af96f6e2abce50610e2ec4601741730457089d4830892f9215e0ca0f4b3e7b425405ba3000da10e1f06f71de52a53448a615d24734206e1b37637436257450058bea00112704e445641c6b696e50bfc454c7cc4a3737e10d1748f4fd1726906a6670f4742b41027f8d4c6d32cd8591b8c2d85c48f3a04a0dcc87bf9918ac5c4bf61ba730c68e051018c43c287dc1cd519cf2a8ecceec852923091d9907765d9a7cc28102ee188e353d04c81962966b8ce1a8b26e27d4905d67490e0c0667390925f0597829842388a9be48c12bc5426bca4dc2b4dccaa653458aa7ad193f12bad0102265282f708407660625e3385379803649aa68fce947a84b88e0013a1d2580da898209062879411575907c98608e5d6df4b3bb69b51e465bd22f929e301e01a09545a80036c8983ec882a0a69cc26a5feaf26b14c59c924d79275b668e5c0c55a40758a3ac02d0e03723e7aede0cf0296b06f19819349a369f594680b2c19bbbe4211489f3c98880b974179366bf16c0136ab00a20b523024501e217308e107f4c5256e4df33e122e2b87640b3f107a39af607ed74e40be5be974f380943528d5c434958ff85549f30e8b2680e634ec848e10d70e62c42aa13b68e5a6c2f2027054841697811411c999908c1011068cb24479a7225ca01851651931785987b72d350d6cb66241b0ce32e7d2cd49e2e65ad0fc1d0fc7c83aa389c63caad8544ce23420da5a8e04280078b081626accd13a0711bc533491de660520a2630d8d8d2ac81cc95b2a951aae398e4593f65b9570607605ce0809c84248193b3d128e89b39ef8ec9494ba46034dd46bc4f5f2445c841b4b4fed8f23608523a2d869878accfec6c6c0e2cb839f6e4fe1583f539637c314270e4739d948418263cbacc117438a091615c4a284f05c484196118584c0224913c45e30a994b443d4fc19fa647b61d44b052018a95d204a000745b4a0843a558f888d6f8ed63c3d194c77d2a00044b21d4ca6957652d241263443100e3ab86e8f5bb8283766486c94595eef628bc805a5e17d812802d4489a16707311c93e015b02a0eaf56b82f52e0089450cdfec9e4563959010c314a811c42e3810542249845e416482714fe5922e87a9a72d435b2d668b961f0fb1d27155accd104a34ffb073544e63734832e285b12ab648a51c6c582da17cb909b23ecf1d09ee4a2915ba44e221069fd23591a1a15946b714e79fbbf41bd098e6c8331d3007096051216c32057110f0e14b437de98c3a051548124e82072aa231da3d03bd3864326829449461baa47809cc8944778f1cbb8116a085661bdf812bd05e0078652747210b53f0b60a4972089c0b1879968cb1720fa38933146306270d1c502aa52715c2f09a6767b52244d8328d033c6a73afce12c8297e57c2d056784d093105009081845bcf9c099c923a904c50de3010428f797980693842a164964de1e1958f9996c15a32a98ac264f644c4671a5f94812bc155a084f40af39333a828403dee8052132543b8f8608aa04c44b8d12002a04e79ae9c070049283dd53c4a8fe135d30031ed1242600289000400000

private def bitIndex (bits : ℕ) : ℕ :=
  let power := bits - (bits &&& (bits - 1))
  (bitTable >>> (11 * (power % 1259))) &&& 2047

private def allBits (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, bits => bits == 0
  | n + 1, bits =>
    if bits == 0 then true
    else
      let a := bitIndex bits
      P a && allBits P n (bits ^^^ ((1 : ℕ) <<< a))

private theorem allBits_sound (P : ℕ → Bool) (fuel bits a : ℕ)
    (h : allBits P fuel bits = true) (hb : bits.testBit a = true) : P a = true := by
  induction fuel generalizing bits with
  | zero =>
    simp only [allBits, beq_iff_eq] at h
    subst h
    simp at hb
  | succ n ih =>
    have hn : bits ≠ 0 := by
      rintro rfl
      simp at hb
    simp only [allBits, beq_iff_eq, if_neg hn, Bool.and_eq_true] at h
    by_cases he : bitIndex bits = a
    · simpa only [he] using h.1
    · exact ih (bits ^^^ ((1 : ℕ) <<< bitIndex bits)) h.2
        (by simp [Nat.testBit_xor, Nat.shiftLeft_eq, he, hb])

private def fermat2 (n : ℕ) : Bool :=
  powMod n 34 2 (n - 1) != 1

private theorem not_prime_of_fermat2 (n : ℕ) (h2 : 2 < n) (hlt : n < 16 ^ 34)
    (hf : fermat2 n = true) : ¬ n.Prime := by
  intro hn
  have hn2 : 2 ≠ n := by omega
  have hcop : Nat.Coprime 2 n := (Nat.coprime_primes Nat.prime_two hn).mpr hn2
  have htot := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hn] at htot
  change 2 ^ (n - 1) % n = 1 % n at htot
  have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have hmod : 2 ^ (n - 1) % n = 1 := htot.trans h1mod
  have hpow : powMod n 34 2 (n - 1) = 2 ^ (n - 1) % n := powMod_eq n 34 2 (n - 1) (by omega)
  simp only [fermat2, bne_iff_ne, ne_eq] at hf
  exact hf (hpow.trans hmod)

/-- Odd primes `< 1250` with doubling count `n` such that `q * 2^n ≥ 1250`. -/
private def smallSieve : List (ℕ × ℕ) := [
  (3,9),(5,8),(7,8),(11,7),(13,7),(17,7),(19,7),(23,6),(29,6),(31,6),(37,6),(41,5),
  (43,5),(47,5),(53,5),(59,5),(61,5),(67,5),(71,5),(73,5),(79,4),(83,4),(89,4),(97,4),
  (101,4),(103,4),(107,4),(109,4),(113,4),(127,4),(131,4),(137,4),(139,4),(149,4),(151,4),(157,3),
  (163,3),(167,3),(173,3),(179,3),(181,3),(191,3),(193,3),(197,3),(199,3),(211,3),(223,3),(227,3),
  (229,3),(233,3),(239,3),(241,3),(251,3),(257,3),(263,3),(269,3),(271,3),(277,3),(281,3),(283,3),
  (293,3),(307,3),(311,3),(313,2),(317,2),(331,2),(337,2),(347,2),(349,2),(353,2),(359,2),(367,2),
  (373,2),(379,2),(383,2),(389,2),(397,2),(401,2),(409,2),(419,2),(421,2),(431,2),(433,2),(439,2),
  (443,2),(449,2),(457,2),(461,2),(463,2),(467,2),(479,2),(487,2),(491,2),(499,2),(503,2),(509,2),
  (521,2),(523,2),(541,2),(547,2),(557,2),(563,2),(569,2),(571,2),(577,2),(587,2),(593,2),(599,2),
  (601,2),(607,2),(613,2),(617,2),(619,2),(631,1),(641,1),(643,1),(647,1),(653,1),(659,1),(661,1),
  (673,1),(677,1),(683,1),(691,1),(701,1),(709,1),(719,1),(727,1),(733,1),(739,1),(743,1),(751,1),
  (757,1),(761,1),(769,1),(773,1),(787,1),(797,1),(809,1),(811,1),(821,1),(823,1),(827,1),(829,1),
  (839,1),(853,1),(857,1),(859,1),(863,1),(877,1),(881,1),(883,1),(887,1),(907,1),(911,1),(919,1),
  (929,1),(937,1),(941,1),(947,1),(953,1),(967,1),(971,1),(977,1),(983,1),(991,1),(997,1),(1009,1),
  (1013,1),(1019,1),(1021,1),(1031,1),(1033,1),(1039,1),(1049,1),(1051,1),(1061,1),(1063,1),(1069,1),(1087,1),
  (1091,1),(1093,1),(1097,1),(1103,1),(1109,1),(1117,1),(1123,1),(1129,1),(1151,1),(1153,1),(1163,1),(1171,1),
  (1181,1),(1187,1),(1193,1),(1201,1),(1213,1),(1217,1),(1223,1),(1229,1),(1231,1),(1237,1),(1249,1)
]

private def smallSieveCheck : Bool :=
  smallSieve.all (fun qn => qn.1 % 2 == 1 && Nat.blt 1 qn.1 && Nat.blt qn.1 1250)

set_option maxHeartbeats 0 in
private theorem smallSieveCheck_ok : smallSieveCheck = true := by decide +kernel

private theorem smallSieve_ok : ∀ qn ∈ smallSieve, qn.1 % 2 = 1 ∧ 1 < qn.1 ∧ qn.1 < 1250 := by
  have h := smallSieveCheck_ok
  simp only [smallSieveCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  intro qn hqn
  obtain ⟨⟨h1, h2⟩, h3⟩ := h qn hqn
  exact ⟨h1, h2, h3⟩

private def uncoveredMask (k p : ℕ) (ds : List ℕ) : ℕ :=
  let cov := applyDivs p ds (applySmall p smallSieve 0)
  let full := (((1 : ℕ) <<< (5 * k)) - 1) ^^^ (((1 : ℕ) <<< 1) - 1)
  full ^^^ (full &&& cov)

private theorem uncoveredMask_testBit (k p : ℕ) (ds : List ℕ) (i : ℕ)
    (hi1 : 1 ≤ i) (him : i < 5 * k)
    (hcov : (applyDivs p ds (applySmall p smallSieve 0)).testBit i = false) :
    (uncoveredMask k p ds).testBit i = true := by
  simp only [uncoveredMask, Nat.testBit_xor, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one]
  have h1 : ¬ i < 1 := by omega
  simp [him, h1, hcov]

private def checkGap (primes : List ℕ) (g : ℕ × ℕ × List ℕ) : Bool :=
  Nat.blt 1249 g.2.1 && Nat.blt (g.2.1 + 10 * g.1) (16 ^ 34) &&
    primes.contains g.2.1 && primes.contains (g.2.1 + 10 * g.1) &&
    allBits (fun i => fermat2 (g.2.1 + 2 * i)) 100 (uncoveredMask g.1 g.2.1 g.2.2)

private theorem checkGap_sound (primes : List ℕ) (hp_all : ∀ q ∈ primes, q.Prime)
    (k p : ℕ) (ds : List ℕ) (h : checkGap primes (k, p, ds) = true) :
    p.Prime ∧ (p + 10 * k).Prime ∧ ∀ q : ℕ, p < q → q < p + 10 * k → ¬ q.Prime := by
  simp only [checkGap, Bool.and_eq_true, Nat.blt_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hp1249, hlt⟩, hpmem⟩, hpgmem⟩, hall⟩ := h
  have hp : p.Prime := hp_all p hpmem
  have hpg : (p + 10 * k).Prime := hp_all (p + 10 * k) hpgmem
  have hp_odd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · exfalso
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h2) with heq | heq <;> omega
    · omega
  refine ⟨hp, hpg, fun q hq1 hq2 hqpr => ?_⟩
  by_cases hpar : (q - p) % 2 = 1
  · have hq_even : q % 2 = 0 := by omega
    rcases (Nat.dvd_prime hqpr).mp (Nat.dvd_of_mod_eq_zero hq_even) with heq | heq <;> omega
  · set i := (q - p) / 2
    have hqeq : q = p + 2 * i := by omega
    have hi1 : 1 ≤ i := by omega
    have him : i < 5 * k := by omega
    have hqs : ∀ qn ∈ smallSieve, qn.1 % 2 = 1 ∧ 1 < qn.1 ∧ qn.1 < p := by
      intro qn hqn
      obtain ⟨h1, h2, h3⟩ := smallSieve_ok qn hqn
      exact ⟨h1, h2, by omega⟩
    cases hcov : (applyDivs p ds (applySmall p smallSieve 0)).testBit i with
    | true =>
      have hnp : ¬ (p + 2 * i).Prime :=
        applyDivs_sound p ds (applySmall p smallSieve 0) i
          (applySmall_sound p smallSieve 0 i hqs (fun h0 => by simp at h0)) hcov
      exact hnp (hqeq ▸ hqpr)
    | false =>
      have hrem : (uncoveredMask k p ds).testBit i = true :=
        uncoveredMask_testBit k p ds i hi1 him hcov
      have hf : fermat2 (p + 2 * i) = true :=
        allBits_sound (fun j => fermat2 (p + 2 * j)) 100 (uncoveredMask k p ds) i hall hrem
      exact not_prime_of_fermat2 (p + 2 * i) (by omega) (by omega) hf (hqeq ▸ hqpr)

private def hasKeys : ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | k, g :: t => g.1 == k && hasKeys (k + 1) t

private theorem hasKeys_mem : ∀ (gs : List (ℕ × ℕ × List ℕ)) (lo k : ℕ),
    hasKeys lo gs = true → lo ≤ k → k < lo + gs.length →
    ∃ p ds, (k, p, ds) ∈ gs
  | [], lo, k, _, hlo, hhi => by
    simp only [List.length_nil] at hhi
    omega
  | (k0, p, ds) :: t, lo, k, hk, hlo, hhi => by
    simp only [hasKeys, Bool.and_eq_true, beq_iff_eq] at hk
    by_cases heq : k = lo
    · subst heq
      rw [← hk.1]
      exact ⟨p, ds, List.mem_cons_self⟩
    · simp only [List.length_cons] at hhi
      obtain ⟨p', ds', hmem⟩ := hasKeys_mem t (lo + 1) k hk.2 (by omega) (by omega)
      exact ⟨p', ds', List.mem_cons_of_mem _ hmem⟩

private def checkChunk (lo hi : ℕ) (cs : List (ℕ × ℕ × List ℕ))
    (gs : List (ℕ × ℕ × List ℕ)) : Bool :=
  hasKeys lo gs && (gs.length == hi + 1 - lo) &&
    chain [] cs && gs.all (checkGap (cs.map (·.1)))

private theorem checkChunk_range (lo hi : ℕ) (cs : List (ℕ × ℕ × List ℕ))
    (gs : List (ℕ × ℕ × List ℕ)) (h : checkChunk lo hi cs gs = true) :
    ∀ k : ℕ, lo ≤ k → k ≤ hi →
      ∃ p : ℕ, p.Prime ∧ (p + 10 * k).Prime ∧
        ∀ q : ℕ, p < q → q < p + 10 * k → ¬ q.Prime := by
  simp only [checkChunk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hkeys, hlen⟩, hchain⟩, hgs⟩ := h
  have hprimes : ∀ q ∈ cs.map (·.1), q.Prime := fun q hq =>
    chain_sound cs [] hchain (by intro r hr; cases hr) q (by rw [List.append_nil]; exact hq)
  intro k hlo hhi
  have hklt : k < lo + gs.length := by omega
  obtain ⟨p, ds, hmem⟩ := hasKeys_mem gs lo k hkeys hlo hklt
  exact ⟨p, checkGap_sound (cs.map (·.1)) hprimes k p ds (hgs (k, p, ds) hmem)⟩

set_option maxHeartbeats 0 in
private def certs_0 : List (ℕ × ℕ × List ℕ) := [
  (142414669,7,[2,2,3,3,11,359633]),
  (142414859,2,[2,2861,24889]),
  (14540153,3,[2,2,2,11,165229]),
  (378043979,2,[2,13,14540153]),
  (3316177,5,[2,2,2,2,3,3,23029]),
  (378044179,2,[2,3,19,3316177]),
  (20831323,2,[2,3,223,15569]),
  (1735961,3,[2,2,2,5,43399]),
  (20831533,2,[2,2,3,1735961]),
  (47326693,2,[2,2,3,7,563413]),
  (47326913,3,[2,2,2,2,2,2,17,43499]),
  (607010093,2,[2,2,13,17,97,7079]),
  (4598563,3,[2,3,73,10499]),
  (101168387,2,[2,11,4598563]),
  (607010323,2,[2,3,101168387]),
  (391995431,11,[2,5,97,404119]),
  (391995671,11,[2,5,11,23,41,3779]),
  (1040581,6,[2,2,3,3,3,5,41,47]),
  (387096133,23,[2,2,3,31,1040581]),
  (193548191,7,[2,5,11,31,211,269]),
  (387096383,5,[2,193548191]),
  (3396377,3,[2,2,2,424547]),
  (944192807,5,[2,139,3396377]),
  (157365511,3,[2,3,5,83,63199]),
  (944193067,2,[2,3,157365511]),
  (1391048047,3,[2,3,3,3,29,71,12511]),
  (1391048317,2,[2,2,3,3,3,3,7,613337]),
  (1855047163,2,[2,3,6197,49891]),
  (1855047443,2,[2,5779,160499]),
  (1948819133,2,[2,2,13,19,839,2351]),
  (1948819423,3,[2,3,11,307,96181]),
  (4758958741,2,[2,2,3,5,293,421,643]),
  (4758959041,31,[2,2,2,2,2,2,3,5,11,11,53,773]),
  (6098051,6,[2,5,5,7,7,19,131]),
  (4024713661,2,[2,2,3,5,11,6098051]),
  (402471397,6,[2,2,3,3,3,17,29,7559]),
  (4024713971,2,[2,5,402471397]),
  (575235637,2,[2,2,3,103,223,2087]),
  (2300942549,2,[2,2,575235637]),
  (27392177,3,[2,2,2,2,7,7,34939]),
  (2300942869,6,[2,2,3,7,27392177]),
  (6291356009,3,[2,2,2,7,31,71,51043]),
  (1373059,2,[2,3,3,3,47,541]),
  (6291356339,2,[2,29,79,1373059]),
  (8605261447,3,[2,3,23,67,577,1613]),
  (8605261787,2,[2,11,11,1409,25237]),
  (10029101,2,[2,2,5,5,100291]),
  (16808773277,2,[2,2,419,10029101]),
  (16808773627,2,[2,3,3,61,1103,13879]),
  (20068818197,3,[2,2,7,479,613,2441]),
  (8547197,2,[2,2,7,31,43,229]),
  (20068818557,2,[2,2,587,8547197]),
  (64454149,6,[2,2,3,3,11,37,53,83]),
  (59942358571,10,[2,3,5,31,64454149]),
  (59942358941,3,[2,2,5,191,331,47407]),
  (1166190437,2,[2,2,19,23,61,10937]),
  (23323808741,2,[2,2,5,1166190437]),
  (1675561,7,[2,2,2,3,5,13963]),
  (23323809121,11,[2,2,2,2,2,3,5,29,1675561]),
  (32267761,43,[2,2,2,2,3,5,7,19207]),
  (53241805651,3,[2,3,5,5,11,32267761]),
  (2298869,2,[2,2,11,13,4019]),
  (53241806041,13,[2,2,2,3,5,193,2298869]),
  (238400521,22,[2,2,2,3,5,17,23,5081]),
  (47203303159,11,[2,3,3,11,238400521]),
  (85513231,6,[2,3,3,5,11,17,5081]),
  (1026158773,2,[2,2,3,85513231]),
  (47203303559,11,[2,23,1026158773]),
  (3044113,5,[2,2,2,2,3,63419]),
  (98276144093,2,[2,2,7,1153,3044113]),
  (431035721,3,[2,2,2,5,1489,7237]),
  (862071443,2,[2,431035721]),
  (98276144503,3,[2,3,19,862071443]),
  (82490815123,2,[2,3,47,47,53,117431]),
  (104950147,2,[2,3,7,17,146989]),
  (82490815543,6,[2,3,131,104950147]),
  (3475477,2,[2,2,3,3,29,3329]),
  (250964194171,3,[2,3,5,29,83,3475477]),
  (179260139,2,[2,17,131,167,241]),
  (250964194601,3,[2,2,2,5,5,7,179260139]),
  (141846299801,3,[2,2,2,5,5,109,467,13933]),
  (591026251,2,[2,3,5,5,5,5,17,73,127]),
  (141846300241,17,[2,2,2,2,3,5,591026251]),
  (6919993,7,[2,2,2,3,3,3,3,59,181]),
  (63816175447,3,[2,3,29,53,6919993]),
  (3776999,7,[2,61,83,373]),
  (120863969,3,[2,2,2,2,2,3776999]),
  (241727939,2,[2,120863969]),
  (63816175897,5,[2,2,2,3,11,241727939]),
  (10996352963,2,[2,7,11471,68473]),
  (21992705927,5,[2,10996352963]),
  (131956235563,3,[2,3,21992705927]),
  (2997779,2,[2,7,233,919]),
  (131956236023,5,[2,13,1693,2997779]),
  (1179757,2,[2,2,3,3,32771]),
  (681753256133,2,[2,2,13,11113,1179757]),
  (25255733,3,[2,2,47,134339]),
  (681753256603,2,[2,3,11,409,25255733]),
  (27237101,2,[2,2,5,5,11,11,2251]),
  (490267819,3,[2,3,3,27237101]),
  (482423533897,5,[2,2,2,3,41,490267819]),
  (482423534377,5,[2,2,2,3,7,31,179,233,2221]),
  (72596651,2,[2,5,5,7,41,5059]),
  (297501075799,3,[2,3,683,72596651]),
  (297501076289,3,[2,2,2,2,2,2,13,541,660949]),
  (303371455241,3,[2,2,2,5,7,17,37,109,15803]),
  (303371455741,10,[2,2,3,5,83,127,367,1307])
]

set_option maxHeartbeats 0 in
private def gaps_0 : List (ℕ × ℕ × List ℕ) := [
  (19,142414669,[1553,1979,2087,2243,2339,4273,5101,7873]),
  (20,378043979,[2731,3319,7699,7753,12799,17599]),
  (21,20831323,[1433,1487,2333,3823,4079]),
  (22,47326693,[1277,1279,1399,1409,1777,1931,2521,2753,2939,5477,6073,6793]),
  (23,607010093,[1297,1949,2339,2447,2657,3677,6661,13147,15413,16661]),
  (24,391995431,[2027,2179,2719,3023,4091,4993,6689,9839,14153]),
  (25,387096133,[1907,2441,2663,2861,15131,19081]),
  (26,944192807,[2239,2543,3089,3119,3907,8423,9013,28789]),
  (27,1391048047,[1439,1993,1997,2633,3433,3491,4397,6991,7333,8543,8689,10133,14437,15313,22091,28387,35171]),
  (28,1855047163,[1307,1471,3863,4421,4733,4909,6673,7159,8369,10903,17539,21179,32909,32971,34361]),
  (29,1948819133,[1657,1699,2017,3079,3491,3643,3947,6329,7001,12391,25609,35267,35747,37861,40289,40559]),
  (30,4758958741,[1663,2087,2467,3779,4339,5323,7727,8069,9257,11131,13171,23399,26813,36749,37253,42577]),
  (31,4024713661,[1433,1709,2789,4591,5563,5857,6563,6971,8087,10111,14369,21851,36749]),
  (32,2300942549,[1831,2053,2281,3613,7489,7933,8689,17107,18947,19597,26681,39139,39191]),
  (33,6291356009,[1483,1523,1637,2281,4057,4211,4967,5807,8707,14221,15053,18127,21601,22727,23603,31643,33107,41729]),
  (34,8605261447,[1607,3557,6367,6521,8263,9011,9833,12251,12289,16477,16747,22571,25579,36067,45233,45943,67619,80929]),
  (35,16808773277,[1439,1511,1759,1861,2897,2903,4903,5051,18307,19273,25457,34469,38921,48533,49927,57557,58937,96043,119701]),
  (36,20068818197,[1559,1601,2333,4271,7349,8233,9791,11807,12893,14723,18521,20101,23857,24049,25841,30839,38303,104639,128761,130411]),
  (37,59942358571,[1429,1489,1847,1931,1993,2203,2347,2531,3011,3413,5867,7549,9049,21059,21269,23201,25037,34211,35437,41999,123407,156259,161167,174673,221773]),
  (38,23323808741,[1291,1459,1571,1801,4013,4093,4219,4591,8861,9949,10663,17377,19037,36161,48187,71887,74377,76537,78593]),
  (39,53241805651,[1669,2269,2399,2753,2837,3361,3407,5827,7393,8009,8263,9901,11867,16699,21059,24749,36697,47387,74897,88547,111091,125899]),
  (40,47203303159,[1283,1543,2551,2999,3823,4549,4973,6569,7027,8011,10163,11677,11731,15551,17939,22129,22259,25763,136603,144167,216679]),
  (41,98276144093,[1303,1499,1811,1871,2011,2137,2819,7919,9491,10159,10181,11131,14629,16349,18089,18517,19793,27143,52691,62131,96137,101341,241873,284587,299861]),
  (42,82490815123,[1543,1697,1777,1913,2417,2819,2879,7487,8069,8233,8291,16747,20389,33223,50993,62773,86561,174197,216379,250123,266587]),
  (43,250964194171,[1307,1439,1667,1787,1993,2069,2281,5023,5659,5693,6389,11597,17099,22277,25589,47869,56909,118799,126743,161957,284957,404779]),
  (44,141846299801,[1483,1993,2861,3169,3389,3691,9769,17107,17681,29077,36341,38231,50957,70271,81239,81527,97871,174851,196159,206993,210943,220169,328051,350429]),
  (45,63816175447,[1409,2039,2677,2903,3671,3697,5743,6451,7753,9511,10343,13001,15473,21419,26267,36599,54563,83423,96643,134587]),
  (46,131956235563,[1471,1709,2003,2083,3491,3793,4637,5153,5711,7499,7621,8699,11731,14621,17299,21559,23917,36343,46639,48767,51283,59113,93001,144611,155317,213881,224267,238009]),
  (47,681753256133,[1483,1709,1831,2003,3847,4027,5519,7547,10771,10799,11953,16189,17569,30553,52457,56597,70913,104059,165947,179923,354743,468491,471749,711967,730837]),
  (48,482423533897,[1321,1327,1619,2087,4973,5179,8101,10601,15643,19477,27409,27983,31727,36559,76651,77611,79757,128351,139999,195907,282241,349207,518017]),
  (49,297501075799,[1303,1423,1433,1459,1493,1831,1879,1997,2029,2251,2441,2819,3911,5113,5507,6737,6917,7621,11443,11551,13553,15259,18313,26449,35419,47881,56467,60937,93913,124339,275131,495433]),
  (50,303371455241,[1489,1523,1567,1579,1597,1721,2027,2459,2579,2689,2953,3067,3191,4013,5711,6779,7001,11483,12829,36527,56921,56941,57781,63281,72973,76207,92413,170971,463663,526501])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_0_ok : checkChunk 19 50 certs_0 gaps_0 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_1 : List (ℕ × ℕ × List ℕ) := [
  (2543309,2,[2,2,227,2801]),
  (5086619,2,[2,2543309]),
  (213637999,3,[2,3,7,5086619]),
  (4700035979,2,[2,11,213637999]),
  (2209016910131,6,[2,5,47,4700035979]),
  (3838831,15,[2,3,5,41,3121]),
  (2209016910641,3,[2,2,2,2,5,7193,3838831]),
  (2336167262449,7,[2,2,2,2,3,3,3,41,419,433,727]),
  (3329657,3,[2,2,2,11,157,241]),
  (2336167262969,3,[2,2,2,7,11,17,67,3329657]),
  (2205492372371,6,[2,5,7,41227,764233]),
  (2205492372901,2,[2,2,3,3,3,3,3,5,5,41,43,51481]),
  (738832927927,3,[2,3,1249,4969,19841]),
  (738832928467,2,[2,3,17,12953,559211]),
  (135982909,2,[2,2,3,3,3,61,20641]),
  (83221540309,2,[2,2,3,3,17,135982909]),
  (2496646209271,3,[2,3,5,83221540309]),
  (225736547,2,[2,7,449,35911]),
  (2496646209821,2,[2,2,5,7,79,225736547]),
  (34356446503,3,[2,3,7,26107,31333]),
  (4260199366373,2,[2,2,31,34356446503]),
  (4260199366933,2,[2,2,3,514531,689981]),
  (19202647,3,[2,3,1481,2161]),
  (4442109925217,3,[2,2,2,2,2,7229,19202647]),
  (170850381761,3,[2,2,2,2,2,2,5,1597,334319]),
  (4442109925787,2,[2,13,170850381761]),
  (156384689009,3,[2,2,2,2,127,5651,13619]),
  (9383081340541,7,[2,2,3,5,156384689009]),
  (153519001,7,[2,2,2,3,5,5,5,73,701]),
  (9383081341121,6,[2,2,2,2,2,2,5,191,153519001]),
  (1693103,5,[2,839,1009]),
  (20761252261751,7,[2,5,5,5,7,7,7,11,13,1693103]),
  (1531499,2,[2,765749]),
  (3062999,7,[2,1531499]),
  (57670145173,2,[2,2,3,3,523,3062999]),
  (346020871039,17,[2,3,57670145173]),
  (20761252262341,2,[2,2,3,5,346020871039]),
  (5368229,2,[2,2,419,3203]),
  (429458321,3,[2,2,2,2,5,5368229]),
  (4872634110067,2,[2,3,31,61,429458321]),
  (4872634110667,2,[2,3,3,7,71,739,737039]),
  (50373857,3,[2,2,2,2,2,13,17,17,419]),
  (9105981382177,5,[2,2,2,2,2,3,7,269,50373857]),
  (9105981382787,2,[2,43,204641,517411]),
  (451842023,5,[2,43,1583,3319]),
  (467204651783,5,[2,11,47,451842023]),
  (9344093035661,2,[2,2,5,467204651783]),
  (77867441969,3,[2,2,2,2,59,379,217643]),
  (9344093036281,7,[2,2,2,3,5,77867441969]),
  (1564159,3,[2,3,103,2531]),
  (12644461143649,7,[2,2,2,2,2,3,3,28069,1564159]),
  (12644461144279,6,[2,3,3,3,19,23,389,389,3541]),
  (22099408494481,7,[2,2,2,2,3,3,5,41,139,313,17207]),
  (22099408495121,3,[2,2,2,2,5,11,59,1601,265861]),
  (2698109,3,[2,2,7,173,557]),
  (5396219,2,[2,2698109]),
  (226641199,11,[2,3,7,5396219]),
  (5120731250207,5,[2,11,13,79,226641199]),
  (5120731250857,5,[2,2,2,3,3,13,69557,78653]),
  (10653514291843,2,[2,3,19,19,19,331,782083]),
  (3198199,3,[2,3,533033]),
  (10653514292503,3,[2,3,3,3,61687,3198199]),
  (83550877,2,[2,2,3,67,103919]),
  (47137733785861,7,[2,2,3,5,9403,83550877]),
  (152057205763,2,[2,3,7,11,11,283,105727]),
  (47137733786531,6,[2,5,31,152057205763]),
  (57236831,7,[2,5,7,817669]),
  (82385435331119,7,[2,719689,57236831]),
  (124563701,2,[2,2,5,5,29,42953]),
  (13730905888633,7,[2,2,2,3,3,1531,124563701]),
  (82385435331799,3,[2,3,13730905888633]),
  (5315340007,3,[2,3,3,37,1697,4703]),
  (15712145060693,2,[2,2,739,5315340007]),
  (67478119,3,[2,3,953,11801]),
  (1889387333,2,[2,2,7,67478119]),
  (102026915983,3,[2,3,3,3,1889387333]),
  (15712145061383,5,[2,7,11,102026915983]),
  (14998144209049,29,[2,2,2,3,3,7,11,13,7351,28309]),
  (14998144209749,2,[2,2,7,17,58907,534889]),
  (138965383978937,3,[2,2,2,7079,31963,76771]),
  (3801661,2,[2,2,3,5,63361]),
  (7641338611,2,[2,3,5,67,3801661]),
  (138965383979647,3,[2,3,7,433,7641338611]),
  (1531117493,2,[2,2,12823,29851]),
  (111113196467011,7,[2,3,5,41,59,1531117493]),
  (111113196467731,3,[2,3,5,29,151,20899,40471]),
  (25785941,7,[2,2,5,17,149,509]),
  (24179270588173,2,[2,2,3,3,7,61,61,25785941]),
  (24179270588903,5,[2,11,13,101,21277,39341]),
  (1168969,23,[2,2,2,3,53,919]),
  (57360609786539,2,[2,109,225089,1168969]),
  (1255157,2,[2,2,7,23,1949]),
  (369016159,3,[2,3,7,7,1255157]),
  (57360609787279,3,[2,3,7,3701,369016159]),
  (5434421,2,[2,2,5,163,1667]),
  (10868843,2,[2,5434421]),
  (21737687,5,[2,10868843]),
  (443622716297,3,[2,2,2,2551,21737687]),
  (72754125472709,2,[2,2,41,443622716297]),
  (145508250945419,2,[2,72754125472709]),
  (5703307,2,[2,3,7,7,19,1021]),
  (22813229,2,[2,2,5703307]),
  (182505833,3,[2,2,2,22813229]),
  (365011667,2,[2,182505833]),
  (10950350011,2,[2,3,5,365011667]),
  (145508250946169,6,[2,2,2,11,151,10950350011]),
  (1827107,2,[2,191,4783]),
  (8175262374011,2,[2,5,447443,1827107]),
  (98103148488133,7,[2,2,3,8175262374011]),
  (1777109,3,[2,2,19,67,349]),
  (98103148488893,2,[2,2,151,91397,1777109]),
  (316861502261,2,[2,2,5,71,1889,118127]),
  (8238399058787,2,[2,13,316861502261]),
  (214198375528463,7,[2,13,8238399058787]),
  (214198375529233,5,[2,2,2,2,3,3,17,31,9533,296083]),
  (1784286641,3,[2,2,2,2,5,23,969721]),
  (471911699384963,2,[2,132241,1784286641]),
  (1067749,2,[2,2,3,11,8089]),
  (471911699385743,5,[2,7,11,29,98963,1067749])
]

set_option maxHeartbeats 0 in
private def gaps_1 : List (ℕ × ℕ × List ℕ) := [
  (51,2209016910131,[1447,1697,1913,2243,2347,2351,2381,3361,4049,4637,5039,7537,10337,17401,19259,23327,31183,77417,136481,263323,266351,328687,340583,379207,388573,417437,482017,533459,630481,761983,908081,1078183,1169747,1325227]),
  (52,2336167262449,[1307,1499,1619,1867,1907,1997,2381,2593,3833,3943,5849,6277,6857,9907,10099,11719,13339,17987,18217,34057,47111,53437,80149,102539,104009,116681,400657,433787,590323,597497,690089,997091,1179047,1308029,1509229]),
  (53,2205492372371,[2251,2467,2819,3257,3491,3889,6089,7541,10627,11353,15973,21397,41201,66361,68729,70913,71293,87853,99571,128747,257321,267737,450071,541369,591317,603923,985013]),
  (54,738832927927,[1399,1619,1861,1987,2039,2083,3371,3697,3701,4561,5077,5209,8623,9173,12251,14081,20753,38671,46997,48991,51913,66221,68041,70297,73189,87407,109589,113017,139487,222109,378193,404113,410323,463093,576217,619987]),
  (55,2496646209271,[1409,1567,1571,1583,2521,2671,2753,3181,3449,3769,4391,4463,5441,5527,5693,5939,6673,8209,9241,9337,11059,13757,22367,24203,26927,29921,35771,54403,91411,114089,120293,131317,203431,313669,668989,971291,1149209,1253249,1307767,1460033]),
  (56,4260199366373,[1367,1453,1523,2269,2659,2707,3109,4523,6481,9319,13313,17449,18367,19037,27701,30319,53777,118843,123727,151007,154871,186917,228341,328429,478169,493873,565283,799979,1507421,1887803,2019137]),
  (57,4442109925217,[1367,1693,1873,2087,2473,2543,2647,2879,4373,4421,4967,5323,6607,17443,39703,67213,75083,79349,95089,160997,370493,433079,463663,654799,668243,1363259,1748951]),
  (58,9383081340541,[1789,1873,2207,2287,2903,3637,3833,4943,5347,12547,17183,18757,21401,23899,24977,45979,50549,57977,60133,68819,70313,71317,120049,275059,277427,424757,468493,491581,515857,590363,660983,688697,861391,2045629,2544797]),
  (59,20761252261751,[1291,1297,1553,2267,2381,2447,2963,3067,3491,3701,4657,4889,5471,5669,6389,6563,8017,10039,10181,15581,15959,23801,25589,50207,50777,139739,245983,270577,335743,494939,526831,709847,905453,1198447,1444483,1525703,2785751]),
  (60,4872634110067,[1259,1399,1447,1567,1621,1789,1889,1951,2293,2347,2381,2591,3889,5927,6203,7177,10529,10667,11593,12511,13397,21377,21673,40429,41189,47317,49877,52837,63649,66919,87151,93113,129443,188609,290201,413869,475283,714143,837451,1186001,1362731]),
  (61,9105981382177,[1697,1733,1871,2659,2851,3821,4229,4339,5737,7433,7547,7669,9787,9817,12107,12487,13313,16699,20921,24419,39791,39929,42929,54331,59879,61837,69439,72169,77261,93493,169159,201767,228989,272411,320609,616277,781321,1017859,2254309]),
  (62,9344093035661,[1367,1459,1709,2437,2789,3677,5953,6917,7577,9473,11177,11437,14009,25439,44543,55903,57829,72139,91463,276629,422431,479879,609107,842969,974737,1030583,1552561,2114351,2842691]),
  (63,12644461143649,[1291,1297,1399,1459,1733,1907,2297,2729,2917,2971,3821,5087,5419,6679,8719,20101,27107,51197,118037,146023,177761,214033,320041,581549,2032783,2501923,2791493,3524503]),
  (64,22099408494481,[1439,1847,2347,2357,2543,2939,3967,4349,5711,8147,8293,14087,27239,27743,28541,36137,191627,213223,244837,248189,297377,792131,1021577,1141999,1661311,1938623,2596241,2628139,4034449,4222843]),
  (65,5120731250207,[1663,1733,2087,2551,2909,3221,3433,4273,4409,5081,5659,7789,8297,10691,12541,13553,26839,31657,45971,45989,49103,51599,62653,71249,77591,86257,89381,90379,96461,168193,318419,412051,479909,715549,869131,1087717,1180691,1814581]),
  (66,10653514291843,[1559,1601,1753,1889,1999,2083,2203,2347,2417,2729,4639,5273,6343,8053,11287,17443,37813,42767,69233,78569,89003,226283,262139,269791,583147,618337,858427,1619383,1825679,1929601,2264113,2498653,2549009]),
  (67,47137733785861,[2099,2617,2659,3253,3499,3527,4019,4679,4801,5843,8219,10889,11689,12791,13781,16103,17029,30259,30529,41969,66107,70583,72019,100981,118687,119611,127703,149269,181927,183487,474491,562193,562753,565391,718241,1001027,1766057,3097279,3175811,5028917,5560007,5732249]),
  (68,82385435331119,[1277,1279,1291,1709,2777,3271,4007,4211,5711,5927,6263,10331,10831,17483,19237,20051,32089,50341,65179,65393,84697,129419,217739,243671,270833,316583,792049,797917,1258207,1336271,1371551,1632919,1769293,4949521,5308553,6605561,8779549]),
  (69,15712145060693,[1433,1609,1759,1933,2311,2339,2447,2711,3271,4219,4339,4441,5801,6029,6043,11821,12037,14177,15451,25537,40277,41641,49459,53819,60509,67453,86579,143419,169777,213649,298013,331301,442237,475721,657413,935861,1149917,1744361,2315063,2343889,3083959]),
  (70,14998144209049,[1447,1709,1777,2161,2377,2711,3217,3323,3739,4451,4787,6553,6907,8423,9103,9679,10273,10457,10607,11399,23417,31963,39233,62057,63499,89209,113209,123493,171077,204101,307919,325849,370213,789739,833713,882031,983267,1815343,2458873,2769967,3588029]),
  (71,138965383978937,[1423,1429,1699,1877,2237,2591,3203,3319,3853,4153,4357,4483,5413,5623,6359,9631,9839,10739,12281,15511,24473,46601,55547,81283,85009,196193,383321,401209,564233,658649,906343,1246513,1670687,1796657,2005859,2327417,2521817,4022147,4251397,5395343,5953459,7451993,10027091,10133533,11143189]),
  (72,111113196467011,[1471,1553,1597,1667,1753,2411,2417,2551,2699,2801,3001,4261,4421,9181,10303,10613,11903,24103,27941,29327,32441,37717,49939,56873,91813,93683,104161,288583,411013,556789,641633,818453,995669,1112779,1194343,1708951,2224283,6728009,8670239]),
  (73,24179270588173,[1481,1553,1621,1721,1873,2069,2767,3187,3343,3769,3847,4073,5351,5851,6569,7489,8231,8963,9241,10639,13709,15391,16097,16273,18311,18839,21517,25031,28151,29437,47491,52609,62053,99317,122503,133669,427433,445321,511831,525541,610301,723467,818383,976601,1440079,1792849,1915619,2925119,3061997,4651741]),
  (74,57360609786539,[1291,1301,1373,1451,1607,1613,2053,2063,2381,2437,2593,2711,2833,3061,3413,4211,4397,7459,8573,11969,12583,18059,18371,20753,22739,37309,61543,62053,75377,82037,122533,131413,375983,420047,537133,641803,1147067,1292593,1633873,2821151,2946649,4072457,4546889]),
  (75,145508250945419,[1289,1381,1489,2011,2069,2347,2389,2593,2939,2957,3037,3833,4337,4549,5281,5479,5743,5861,5869,7993,9391,10163,10211,14177,14633,17959,23369,25343,26339,44851,61717,143569,260809,388109,431833,491783,572419,1072429,3024689,4433729,4493407,4671479,8227007,8487313]),
  (76,98103148488133,[1319,1453,1543,1699,1873,1949,2087,2131,2377,2389,3049,3299,3331,4651,8839,9137,10331,13267,15053,15817,17939,18461,20023,21221,27329,27803,35327,36587,44207,65557,73589,76757,172321,233713,241079,256603,305029,690509,707261,857539,877169,1292251,1573541,1575677,1700047,1896527,4216957,4770253,5135917,7295833,7552613]),
  (77,214198375528463,[1259,1483,1493,1571,1601,2011,2251,2699,2963,3041,3169,3371,4177,4363,5101,5657,6121,6977,7151,8147,8819,9803,10477,10513,10883,11593,12979,15641,19583,22153,22571,23899,28319,28559,36217,39877,41039,50513,63629,99761,145399,168253,186793,444893,681773,696053,885893,1882717,2431061,3341839,5712529,6873949,7619543,8810441,10141727,10184129,11518289,12478331]),
  (78,471911699384963,[1289,1361,1399,1459,2203,2381,2473,2731,2777,3329,3547,6323,6827,7129,8443,9397,9923,10601,11329,13337,27827,39703,42709,47309,47869,54493,55009,59011,86353,90511,106367,114859,159233,212791,223637,251533,259009,271853,316777,434461,577331,2129819,2183789,2321017,3600917,3848447,4147147,7128749,10213799,10622099,13360511,13747933,14220197])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1_ok : checkChunk 51 78 certs_1 gaps_1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_2 : List (ℕ × ℕ × List ℕ) := [
  (1675949791,6,[2,3,5,211,264763]),
  (678106044936511,6,[2,3,5,13487,1675949791]),
  (161453820223,5,[2,3,3,23,647,602759]),
  (968722921339,3,[2,3,161453820223]),
  (678106044937301,2,[2,2,5,5,7,968722921339]),
  (69447659,2,[2,7,1609,3083]),
  (57085975699,3,[2,3,137,69447659]),
  (486258341004083,2,[2,4259,57085975699]),
  (9530173,2,[2,2,3,3,19,13933]),
  (486258341004883,5,[2,3,3,3,3,314957,9530173]),
  (16522393,5,[2,2,2,3,688433]),
  (991343581,6,[2,2,3,5,16522393]),
  (518557948410967,5,[2,3,87181,991343581]),
  (518557948411777,10,[2,2,2,2,2,2,2,3,7,13,1549,2137,4483]),
  (3765661288541,2,[2,2,5,29,37,37,1093,4339]),
  (497067290087413,2,[2,2,3,11,3765661288541]),
  (497067290088233,3,[2,2,2,23,97,271,4733,21713]),
  (507747400047473,3,[2,2,2,2,13,13,1181,8941,17783]),
  (23208931,3,[2,3,3,3,3,3,5,9551]),
  (507747400048303,3,[2,3,67,54421,23208931]),
  (110709923,2,[2,19,41,71059]),
  (245333189369,3,[2,2,2,277,110709923]),
  (670250273356109,2,[2,2,683,245333189369]),
  (41993863,3,[2,3,107,149,439]),
  (664930826743,3,[2,3,7,13,29,41993863]),
  (167562568339237,2,[2,2,3,3,7,664930826743]),
  (670250273356949,2,[2,2,167562568339237]),
  (29294307649,11,[2,2,2,2,2,2,3,3,2003,25391]),
  (135632644414871,7,[2,5,463,29294307649]),
  (2441387599467679,6,[2,3,3,135632644414871]),
  (1201470275329,17,[2,2,2,2,2,2,2,2,3,199,2339,3361]),
  (2441387599468529,3,[2,2,2,2,127,1201470275329]),
  (2830573,2,[2,2,3,3,3,26209]),
  (844893392671019,2,[2,9941,15013,2830573]),
  (5629079,14,[2,7,13,157,197]),
  (12801415040483,2,[2,17,211,317,5629079]),
  (844893392671879,3,[2,3,11,12801415040483]),
  (5352419,2,[2,593,4513]),
  (18668303,5,[2,613,15227]),
  (1598729274799313,3,[2,2,2,2,5352419,18668303]),
  (131524331,2,[2,5,7,7,47,5711]),
  (29198401483,5,[2,3,37,131524331]),
  (1598729274800183,5,[2,7,3911,29198401483]),
  (277900416100927,6,[2,3,3,3,47,101,103,2683,3923]),
  (4846187,2,[2,37,43,1523]),
  (28672069,7,[2,2,3,29,47,1753]),
  (277900416101807,5,[2,4846187,28672069]),
  (8825969,3,[2,2,2,2,61,9043]),
  (741381397,5,[2,2,3,7,8825969]),
  (3346735005760637,2,[2,2,7,161221,741381397]),
  (61976574180769,11,[2,2,2,2,2,3,13,142711,347981]),
  (3346735005761527,17,[2,3,3,3,61976574180769]),
  (2069461000669981,2,[2,2,3,5,67,167,50129,61493]),
  (1348569623,5,[2,41,761,21611]),
  (2069461000670881,7,[2,2,2,2,2,3,5,23,139,1348569623]),
  (1230067,2,[2,3,3,3,3,3,2531]),
  (4920269,2,[2,2,1230067]),
  (9840539,2,[2,4920269]),
  (1744027311944761,19,[2,2,2,3,5,757,1951,9840539]),
  (2980886581,6,[2,2,3,3,5,7,7,337969]),
  (1744027311945671,7,[2,5,41,1427,2980886581]),
  (3634771811117,2,[2,2,29,140773,222587]),
  (4020057623095403,2,[2,7,79,3634771811117]),
  (44507791,6,[2,3,3,5,149,3319]),
  (128182438081,14,[2,2,2,2,2,2,3,3,5,44507791]),
  (4020057623096323,3,[2,3,5227,128182438081]),
  (99549335117,2,[2,2,7,7,11,3511,13151]),
  (3877048405466683,2,[2,3,6491,99549335117]),
  (10754369,3,[2,2,2,2,2,2,168037]),
  (3877048405467613,2,[2,2,3,3,827,12109,10754369]),
  (9438544090485889,19,[2,2,2,2,2,2,2,3,7,10333,10559,32183]),
  (1054607,7,[2,7,75329]),
  (9438544090486829,2,[2,2,79,103,274973,1054607]),
  (357199552843733,2,[2,2,1201,231223,321571]),
  (5000793739812263,7,[2,7,357199552843733]),
  (110276737,5,[2,2,2,2,2,2,2,3,287179]),
  (5000793739813213,2,[2,2,3,11,343543,110276737]),
  (5146835719824811,10,[2,3,3,5,11,2153,10979,219937]),
  (1420577,3,[2,2,2,2,2,103,431]),
  (120768667,2,[2,3,37,661,823]),
  (5146835719825771,3,[2,3,5,1420577,120768667]),
  (5415235361,3,[2,2,2,2,2,5,1597,21193]),
  (11794382616259,2,[2,3,3,11,11,5415235361]),
  (10048813989052669,6,[2,2,3,71,11794382616259]),
  (5794961,3,[2,2,2,2,5,17,4261]),
  (5024406994526819,2,[2,47,239,38593,5794961]),
  (10048813989053639,7,[2,5024406994526819]),
  (12342331,15,[2,3,3,5,7,11,13,137]),
  (37458851161691,2,[2,5,7,191,227,12342331]),
  (19403684901755939,2,[2,7,37,37458851161691]),
  (1855391556871,3,[2,3,3,3,5,829,2459,3371]),
  (19403684901756919,3,[2,3,3,7,83,1855391556871]),
  (1201247,5,[2,600623]),
  (2764496039544377,3,[2,2,2,2179,132019,1201247]),
  (7939081,14,[2,2,2,3,3,3,5,7351]),
  (47634487,3,[2,3,7939081]),
  (476344871,7,[2,5,47634487]),
  (600194537461,10,[2,2,3,3,5,7,476344871]),
  (2764496039545367,5,[2,7,7,47,600194537461]),
  (13164527,5,[2,37,41,4339]),
  (22439962446379651,2,[2,3,3,5,5,29,130619,13164527]),
  (2037491,2,[2,5,7,13,2239]),
  (220270543,3,[2,3,71,517067]),
  (22439962446380651,6,[2,5,5,2037491,220270543]),
  (6584249593,5,[2,2,2,3,3,3,3,137,74167]),
  (21743496643443551,7,[2,5,5,66047,6584249593]),
  (1325111,13,[2,5,132511]),
  (18572755777,10,[2,2,2,2,2,2,3,73,1325111]),
  (111436534663,3,[2,3,18572755777]),
  (21743496643444561,7,[2,2,2,2,3,3,5,271,111436534663]),
  (152011061,2,[2,2,5,101,75253]),
  (24873160697653789,17,[2,2,3,3,13,127,2753,152011061]),
  (3155063887,17,[2,3,3,3,3,3,3,13,19,8761]),
  (170373449899,11,[2,3,3,3,3155063887]),
  (24873160697654809,17,[2,2,2,3,7,11,79,170373449899])
]

set_option maxHeartbeats 0 in
private def gaps_2 : List (ℕ × ℕ × List ℕ) := [
  (79,678106044936511,[1327,1399,1423,2081,2113,2309,3209,3253,3671,4139,5297,6091,6737,6793,7219,12113,12517,17231,17981,19697,23071,45077,61667,69463,120539,141311,194521,204367,249593,375091,473257,490697,506843,783323,1385749,2574043,2673397,2706169,5077609,6659201,11829437,13173467,13721297,15583129,17792279,19582007,19642001,20943401]),
  (80,486258341004083,[1319,1459,1499,1609,1697,1723,1759,1847,2549,2579,2789,3271,3331,3769,5081,6659,7079,8117,8597,12101,13613,15461,23537,24371,26119,27239,27767,33679,74729,122231,136739,153281,229981,288493,975011,983189,1435079,1631521,2084833,3072169,3142387,10562393,13936423,21608617]),
  (81,518557948410967,[1307,1481,1777,1877,2099,2521,2621,2741,3019,3079,3313,3511,3527,3803,5779,7213,7549,7907,8093,10103,10889,11783,13309,24251,29327,31513,71479,89101,92251,115849,116269,152381,185821,265757,335719,417293,452731,1255337,1384861,1558813,1954177,2749919,4131031,6165251,6315371,7859039,8842123,12272257,12478483]),
  (82,497067290087413,[1283,1291,1303,1367,1523,1559,1627,1733,1973,1999,2243,2309,2543,3769,4229,9439,9923,10141,13687,15761,19963,20393,20663,21737,22307,23041,23197,28433,32719,42989,43867,44293,63397,64171,65983,72469,104561,108961,135007,141709,209221,305873,479753,655351,681047,698653,1366753,2207251,3493513,8309659,9921907]),
  (83,507747400047473,[1511,1579,1627,4001,4003,4073,4093,4273,4799,5281,5557,7331,7577,7673,14149,16979,19403,21383,23669,25163,31547,42467,53777,69247,99707,112913,135599,212987,218839,250027,260723,301493,563119,706033,1426543,1464241,1506091,1736051,1755883,2526383,2721871,3928453,4358059,4476949,7193707,7860187,8678783,9241039,11649479,14308661,16664477]),
  (84,670250273356109,[1307,1493,1613,1907,2357,2647,2851,2971,3499,4421,4931,5011,5101,5413,5927,9431,9547,10663,12433,12497,12893,13789,15661,17669,20873,30871,34159,35839,38821,46853,49927,109013,141023,172009,204437,273061,394739,466073,541271,564103,997333,1049339,1070021,1277021,1853749,1872547,1939381,1995061,2017079,2188231,2729777,3707813,6642487,7602743,7955543,16616023]),
  (85,2441387599467679,[1399,1429,1583,1609,1619,1879,2039,2129,2239,2281,2333,2851,3217,3643,3673,4129,4591,4603,4831,5197,5801,6263,6733,6967,9433,10883,19403,21647,22067,26681,40973,46153,78779,144583,278147,326149,334133,472847,484361,505819,554347,755401,960353,974411,1054549,1639999,2748241,3552713,4978199,12533237,13380149,22075687,23949293,35964023]),
  (86,844893392671019,[1319,1327,1373,1453,1721,1993,2027,2269,2659,3217,3391,3677,5003,5501,6803,7883,8689,10331,10531,10631,11173,12433,15679,17443,17599,25633,25759,43607,54497,72269,75539,77747,113117,119293,145963,152239,158009,265231,388277,408809,443629,697069,863509,1316983,1495279,1708807,2002079,2023817,4177609,4875133,7536647,9044831,9234521,10135201,12422119,17168491,18137213,18944857,23431477]),
  (87,1598729274799313,[1319,1499,1723,1759,1811,1973,2459,2791,2897,3001,3217,3559,4073,4513,6163,6991,7741,8867,9433,10949,11173,14731,17489,18181,19237,22541,30181,33773,36343,37123,43517,63577,67121,98909,99709,116681,511409,557087,608519,672323,831631,1215779,1531843,1626901,1729307,2197189,2306063,2846323,4106279,5533709,5824843,11158333,26048821,31756253,39528631]),
  (88,277900416100927,[1423,1439,1531,1549,1583,1667,1747,2383,2437,2543,3511,3557,3853,5437,6271,6359,6491,6673,6977,7079,7159,7759,7951,9199,10733,11471,12347,13477,13709,15101,19069,32579,41981,43963,65617,71263,90121,141221,228359,245389,342239,343963,344753,390953,482897,551917,572699,928607,1516633,1584017,1802683,3129617,4982897,5952083,5995043,6575299,6674891,8669929,12477239,15995713]),
  (89,3346735005760637,[1447,1543,1583,1949,2053,2399,2441,2633,2791,2797,2917,3037,3547,4423,4637,4723,4759,5639,6343,6781,6907,7933,8291,8783,9181,9419,10079,11351,15073,15761,18679,19541,23609,24071,37991,39563,50051,54167,78017,141257,181123,199687,213553,239137,276763,294781,775939,899051,1346341,2182057,2331751,8857399,9279559,9472109,11613463,14413517,20686279,21243527,44008819]),
  (90,2069461000669981,[1447,1951,2069,2441,2521,2749,2797,2851,2857,3853,4127,4861,5647,6977,7817,8369,8609,9871,11953,12821,14449,15749,18493,22031,22189,23011,32009,32503,32869,38351,40039,49211,59183,61871,65213,72679,129127,203659,544727,940183,1323533,1568173,1594597,1639811,2402837,2839049,4220297,4288937,4603723,7671101,8689169,13831459,15257603,15350551,18692689,24167147]),
  (91,1744027311944761,[1259,1439,1697,1723,1741,1753,2111,2213,2383,2621,3011,3889,3907,4447,4951,5927,5939,6203,6221,6553,7549,9403,12157,15671,17321,17669,18913,23531,25801,26053,26959,31477,34781,34913,35603,44383,50129,66373,68531,71389,92387,125731,189253,209213,260329,375647,389773,437287,450451,486139,681061,907267,1591391,2001199,2338631,4462877,5825041,6102953,6553297,8994569,10961033,16688899,19698127,22931969,27399433]),
  (92,4020057623095403,[1289,1307,1423,1741,2437,2441,2503,2549,2677,2819,3271,3461,3907,4139,4261,4637,4999,6361,6763,7489,7753,7907,7949,8609,8677,8737,9907,12329,12347,13633,15121,15649,16879,18461,21773,22303,26339,42689,44123,46957,68639,78427,84229,107843,153739,160441,232987,363757,485171,932473,1137527,2554477,2813453,2916161,3580691,3791377,5365741,7226833,9291389,11075297,15774197,16544959,18273791,22119443,49263913,58169873]),
  (93,3877048405466683,[1451,1747,1753,1823,2633,3491,4723,5399,5591,5953,7481,8999,10321,12113,15101,18457,19181,23063,23203,31121,44371,51637,53527,67477,74929,99761,102859,103889,106453,113909,121309,178261,209977,254623,279593,370493,405679,485137,1009531,1239533,1499243,2034343,2215013,2362909,2691443,2713817,3537103,5633807,6972863,8244329,12184589,20017997,23884961,25449251,25626137,33479533,38206387,50292383]),
  (94,9438544090485889,[1327,1613,1801,2099,2347,2731,2887,2999,3643,3943,3947,5113,5651,5881,7001,8087,9067,9461,10139,11321,13103,13411,14767,15647,21617,27179,27631,29243,29251,50929,52021,52181,57347,68261,81017,85009,103471,104987,149899,388231,445091,582949,1532449,1670717,2058541,2577661,2801891,6159007,6294979,6430847,9721589,12245951,17533741,17788061,18100763,24183413,33110879,34069339,66234547]),
  (95,5000793739812263,[1283,1429,1481,1627,1657,1663,1783,2027,2141,2287,2341,3203,3217,3457,3583,3709,4673,5647,5657,5851,6007,8543,9127,10007,10037,10853,12907,12941,13417,32303,37619,41903,47563,48947,53129,60901,61609,98081,127931,135131,182141,215063,281327,283121,347609,542123,574477,635821,924709,1126201,1215769,1405513,1423931,1857707,1987123,2737607,2828951,2885431,2929813,4911197,5349437,14090443,16328057,21444457,23771747,42952123,53439469,59873753,62994457]),
  (96,5146835719824811,[1301,1307,1373,1459,1481,2129,2179,2459,2593,2677,2791,2861,3271,3343,3449,4001,4007,4289,5009,5237,6703,7577,8963,9187,9463,13109,14207,15919,17167,17599,42667,51287,53411,68279,86269,102043,103291,124493,140411,197479,497771,713281,995623,1014989,1230181,1527371,2382701,2875871,3558223,4055833,6514817,7541921,7640749,7988579,9684707,11744273,15182603,20186461,23455759,59599069]),
  (97,10048813989052669,[1277,1439,1499,1559,1721,1867,2027,2203,2801,2879,4561,4679,6053,7027,8297,9091,9851,10177,10631,10667,10733,14303,17497,22961,23539,29803,29873,32713,33161,52363,78809,84143,90313,124561,143567,174659,199033,219451,301267,368279,383693,540823,777251,1142599,1359727,1444523,2379521,7571441,8572903,11879341,42315191,52168891,87074947,89285219,95090417]),
  (98,19403684901755939,[1481,1693,1723,1777,1783,1801,1831,2153,2293,2687,2729,3343,3389,4297,5651,6337,7159,7433,9013,10513,12541,17387,23609,23813,24373,25453,25609,26951,62753,88747,98729,131449,169691,173249,212909,225347,271729,288733,331547,346649,397073,849253,1069583,1556369,2833763,7016921,11834477,16161953,29256103,35315461,68983891,72758219,105365191,139210681]),
  (99,2764496039544377,[1297,1301,1381,1747,1811,1847,1913,1973,2357,2671,2677,2767,2791,2801,3313,3499,3539,3607,3769,4129,4349,4651,5669,5701,6449,6529,8387,9851,12641,18859,19441,22651,24517,24977,28513,34253,51413,75731,78893,80309,83267,84481,137341,156511,246473,765131,1230367,1266079,1295611,1523429,1593299,2798933,3077839,5260337,5890459,7189669,7455499,10591297,11856659,16237489,16605803,20448853,20515361,23696719,26209319,27286213,31521229]),
  (100,22439962446379651,[1283,1373,1453,1487,1493,1597,1693,1733,1823,1871,1949,1997,2063,2887,2953,3461,3917,3989,4093,4273,6373,7229,8461,9007,9839,9923,12757,14107,14153,14323,16421,17239,22531,23761,26693,46061,46451,46807,47639,48989,65003,66037,69257,77137,92941,221471,307243,1509749,2907287,5109037,5779661,8196557,12039277,13716517,20303147,23887217,30605849,44789839,46339919,78975049]),
  (101,21743496643443551,[1531,1901,2239,2551,2591,2749,3257,3457,3761,3853,4019,4759,4801,5347,5669,6101,6481,7499,10859,11093,13001,13043,14087,14461,19259,19309,26317,28051,30119,33769,56681,58393,61991,67391,75193,122557,126517,130183,195907,274853,280199,314597,374993,400579,422377,540961,577067,835033,921563,1010791,1139503,3402277,3535663,3824663,12165011,12362071,22486187,23401519,31957267,33321359,47769979]),
  (102,24873160697653789,[1279,1283,1301,1453,1483,1499,1511,1699,1723,1759,2087,2437,2707,2879,2969,2971,3911,3919,5153,5507,5743,6173,6521,7351,11279,12263,17929,24989,25301,26293,31387,31547,32803,33347,34283,34841,40759,42443,82223,91463,103177,104851,268003,392963,445633,511787,1216147,1760117,2413777,2633447,2760913,3022309,3105269,3210661,4412041,5699627,9231791,10590131,10787951,13482137,15963551,29371649,31769887,36708167,47811487])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_2_ok : checkChunk 79 102 certs_2 gaps_2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_3 : List (ℕ × ℕ × List ℕ) := [
  (7079053,2,[2,2,3,589921]),
  (21028354658071549,6,[2,2,3,59,193,21739,7079053]),
  (7657813058293,6,[2,2,3,3,677,6481,48481]),
  (21028354658072579,2,[2,1373,7657813058293]),
  (4403699,2,[2,13,169373]),
  (13094537,3,[2,2,2,7,13,17987]),
  (46246848392875127,5,[2,401,4403699,13094537]),
  (7758139,2,[2,3,29,44587]),
  (46246848392876167,3,[2,3,3,7,223,353,601,7758139]),
  (4154209,7,[2,2,2,2,2,3,109,397]),
  (24102720619,2,[2,3,967,4154209]),
  (13893290219203981,6,[2,2,3,5,13,739,24102720619]),
  (2729569,11,[2,2,2,2,2,3,28433]),
  (9980237,2,[2,2,7,431,827]),
  (13893290219205031,13,[2,3,5,17,2729569,9980237]),
  (934232687,5,[2,5693,82051]),
  (45801691712863,3,[2,3,8171,934232687]),
  (15114558265244791,11,[2,3,5,11,45801691712863]),
  (363047533,2,[2,2,3,59,512779]),
  (15114558265245851,2,[2,5,5,173,4813,363047533]),
  (44583087499,2,[2,3,41,73,271,9161]),
  (83122134991935569,3,[2,2,2,2,19,6133,44583087499]),
  (46013315947,2,[2,3,13,167,499,7079]),
  (1065668397332521,13,[2,2,2,3,5,193,46013315947]),
  (83122134991936639,3,[2,3,13,1065668397332521]),
  (14276069,2,[2,2,19,187843]),
  (713803451,2,[2,5,5,14276069]),
  (134195048789,2,[2,2,47,713803451]),
  (8398999713605933,2,[2,2,15647,134195048789]),
  (50393998281635599,3,[2,3,8398999713605933]),
  (1262231,11,[2,5,126223]),
  (47871157,2,[2,2,3,79,50497]),
  (50393998281636679,3,[2,3,139,1262231,47871157]),
  (1221463,3,[2,3,3,11,31,199]),
  (117260449,7,[2,2,2,2,2,3,1221463]),
  (68402499016330903,3,[2,3,1733,56101,117260449]),
  (592126895917,2,[2,2,3,3,62129,264739]),
  (450016440896921,3,[2,2,2,5,19,592126895917]),
  (68402499016331993,3,[2,2,2,19,450016440896921]),
  (14293739,2,[2,19,509,739]),
  (9891267389,2,[2,2,173,14293739]),
  (237390417337,5,[2,2,2,3,9891267389]),
  (488074698044873,3,[2,2,2,257,237390417337]),
  (21475286713974413,2,[2,2,11,488074698044873]),
  (1748653,2,[2,2,3,145721]),
  (46519111,7,[2,3,3,3,3,5,11,23,227]),
  (21475286713975513,7,[2,2,2,3,11,1748653,46519111]),
  (45200100961,13,[2,2,2,2,2,3,3,5,7,7,7,91513]),
  (96547415652697,10,[2,2,2,3,89,45200100961]),
  (98478363965750941,10,[2,2,3,5,17,96547415652697]),
  (28325573,2,[2,2,11,37,127,137]),
  (3234100622849,3,[2,2,2,2,2,2,2,2,2,223,28325573]),
  (98478363965752051,12,[2,3,5,5,7,29,3234100622849]),
  (2935379,2,[2,83,17683]),
  (5870759,11,[2,2935379]),
  (11741519,11,[2,5870759]),
  (9534113429,2,[2,2,7,29,11741519]),
  (19182559946240569,13,[2,2,2,3,83833,9534113429]),
  (364354960231,6,[2,3,3,5,23,181,972469]),
  (19182559946241689,3,[2,2,2,6581,364354960231]),
  (40221757,2,[2,2,3,3,23,31,1567]),
  (128626712407417247,5,[2,11,19,1861,4111,40221757]),
  (98972250749,2,[2,2,7,7,7,83,337,2579]),
  (128626712407418377,5,[2,2,2,3,54151,98972250749]),
  (3133128694309,2,[2,2,3,3167,7187,11471]),
  (31331286943091,2,[2,5,3133128694309]),
  (79017505670475503,5,[2,13,97,31331286943091]),
  (830883583,3,[2,3,3,3,3,3,3,29,43,457]),
  (79017505670476643,2,[2,113,420799,830883583]),
  (89029217729,3,[2,2,2,2,2,2,11,59,569,3767]),
  (293464161465135373,2,[2,2,3,3,3,23,1327,89029217729]),
  (8848343528467,2,[2,3,13,196879,576193]),
  (293464161465136523,2,[2,7,23,103,8848343528467]),
  (274262242333,5,[2,2,3,13,37,1069,44449]),
  (58904398834827743,5,[2,7,23,23,29,274262242333]),
  (85626257,3,[2,2,2,2,1439,3719]),
  (58904398834828903,3,[2,3,3,29,41,32143,85626257]),
  (241004083,3,[2,3,11,1091,3347]),
  (67481143241,3,[2,2,2,5,7,241004083]),
  (1277148116979167,5,[2,9463,67481143241]),
  (125160515463958367,5,[2,7,7,1277148116979167]),
  (262413023029,2,[2,2,3,13,29,67,865741]),
  (2624130230291,2,[2,5,262413023029]),
  (125160515463959537,3,[2,2,2,2,11,271,2624130230291]),
  (59465407,6,[2,3,7,11,13,9901]),
  (181042197317796421,6,[2,2,3,3,5,1009,16763,59465407]),
  (74391601,13,[2,2,2,2,3,5,5,47,1319]),
  (181042197317797601,3,[2,2,2,2,2,5,5,313,9719,74391601]),
  (1772300168713,5,[2,2,2,3,3,19,1933,670223]),
  (83673835565278157,2,[2,2,11,29,37,1772300168713]),
  (68263703,5,[2,13,349,7523]),
  (1549515473431099,2,[2,3,307,12323,68263703]),
  (83673835565279347,11,[2,3,3,3,1549515473431099]),
  (354749163541,7,[2,2,3,5,11471,515429]),
  (399081457010391689,3,[2,2,2,13,29,373,354749163541]),
  (470412737,3,[2,2,2,2,2,2,53,138683]),
  (38851387948831,6,[2,3,5,2753,470412737]),
  (466216655385973,2,[2,2,3,38851387948831]),
  (399081457010392889,3,[2,2,2,107,466216655385973]),
  (467250693994588501,6,[2,2,3,3,5,5,5,31,233,1307,1567,7019]),
  (467250693994589711,13,[2,5,67,1409,1433,1613,214133]),
  (3240386761,11,[2,2,2,3,5,13,89,23339]),
  (9325833098159,7,[2,1439,3240386761]),
  (80873624627234849,3,[2,2,2,2,2,271,9325833098159]),
  (57338149201,13,[2,2,2,2,3,5,5,1559,30649]),
  (80873624627236069,2,[2,2,3,117539,57338149201]),
  (11593423,5,[2,3,3,3,17,73,173]),
  (2990227,3,[2,3,73,6827]),
  (12828073831,3,[2,3,5,11,13,2990227]),
  (892327717188081079,3,[2,3,11593423,12828073831]),
  (44332427,2,[2,67,330839]),
  (1517564144877691,2,[2,3,5,7,13,12539,44332427]),
  (892327717188082309,2,[2,2,3,7,7,1517564144877691])
]

set_option maxHeartbeats 0 in
private def gaps_3 : List (ℕ × ℕ × List ℕ) := [
  (103,21028354658071549,[1291,1301,1399,1429,1621,1721,1747,2237,2371,2609,3371,3533,3539,3581,3617,3637,3823,3967,4513,4889,5167,6299,6977,6991,7151,7589,9391,12113,12799,16979,17027,17167,18461,20857,38447,40063,44059,44543,80209,86677,141223,158959,348827,351667,480059,571867,661187,818249,1005481,1142777,1421249,1423759,2293219,2477071,2500709,3004123,3618509,3865361,11545727,13562123,16144991,31350749,41531023,52365461,110802781,111349621]),
  (104,46246848392875127,[1279,1289,1361,1453,1471,1733,1823,2003,2083,2957,3011,3257,3329,3919,4441,4643,4817,5437,6473,7283,7331,8269,8867,9421,10091,10139,10937,11839,17929,21587,21739,28661,29059,34519,36791,44809,52489,97177,134989,168943,215531,239999,360649,496669,665557,669433,761389,921517,1279181,1604131,1608743,1662547,1777043,1891243,2631527,2731357,4835891,8659921,10659919,11804167,13111289,16036591,19256651,39020843,93910387]),
  (105,13893290219203981,[1289,1409,1699,1867,1931,2039,2087,2357,2447,2917,3049,3169,3583,3719,3833,4261,4871,4903,6959,8663,10781,12973,14821,14947,15149,16903,17027,20089,24169,24859,26249,29881,39209,39541,40823,68521,112249,146347,228523,295949,362561,414833,460637,596279,930991,1123961,4661959,6053933,8885689,13446611,15880939,16237301,17237039,21481177,48107131]),
  (106,15114558265244791,[1709,1873,1933,2089,2207,2539,2593,3079,3137,3823,4229,4583,4657,5449,5591,6199,6689,8513,9587,10337,16063,16829,23063,23279,23819,45389,61441,61667,63521,81463,94273,104971,152599,154439,165701,178907,184157,186601,189977,214787,218117,364747,394931,411503,633613,991621,1099057,1160111,1645099,2140273,2158061,2215111,2393707,2688701,2769551,3045503,3401689,3692407,4712237,5480591,7141033,8222243,9309661,11275219,29833411,37381489,43158919,53804111,120834947]),
  (107,83122134991935569,[1259,1327,1367,1487,1523,1621,1871,2851,2953,3011,3533,4357,4591,4933,5021,5669,6247,6529,7873,7963,8353,8693,8867,9403,9461,9791,11981,12263,13649,14033,14891,15139,17449,23599,24097,34439,37039,48781,51431,59743,62143,99439,135799,237857,245747,277549,347609,413093,528191,823663,1206743,2287421,3613331,4481537,4485839,5271667,6506221,6578177,8147509,8163497,19088717,41953427,43877657,82423541]),
  (108,50393998281635599,[1279,1433,1451,1523,1777,2111,2153,2341,2423,2711,2957,3061,3469,3727,3803,3821,3853,4093,4229,4441,5927,6353,6673,8429,8719,9001,9103,10427,10487,11071,11633,14177,16519,18199,18617,28921,29153,30119,34231,45053,59077,72859,82373,82763,137713,198571,221831,439903,475859,574529,1101169,1104379,1241341,1386211,2095601,5249183,9068993,9979537,14881063,14974699,15057143,15658103,15665953,29135657,38088887,41147279,91481581,102054517]),
  (109,68402499016330903,[1307,1327,1451,1493,1663,1741,2267,2441,2593,2621,2791,3023,3067,3109,3343,5531,6011,8377,10477,10487,10667,10987,12473,15551,15887,18047,20029,20611,21211,26573,28597,43933,49223,49549,70067,75979,78571,96331,139871,146563,154933,194891,204641,207433,320431,433571,551927,644753,761381,923227,948767,1175371,1891249,2577031,2786423,4400897,4986139,5310037,6122309,7588829,11031551,11094403,11261221,13379789,13695641,13756079,17692783,18023683,45516083,80063959,199931197]),
  (110,21475286713974413,[1307,1487,1549,1747,1759,1777,1787,1889,2131,2143,2699,3299,3631,3847,4133,4817,5471,5807,5849,7307,7879,8209,8537,9127,9209,12517,14557,15307,23557,26171,37847,39679,48757,59929,62233,67933,74453,77591,88919,89833,123457,126317,133271,136879,143971,150169,210359,238709,309823,377129,768643,1037593,1264049,1370573,1445407,1528463,1797337,1954679,1956859,1998109,2038639,2189339,2494753,3798317,7320637,9783451,10224437,15173437,20811463,22248013,28458307,75623063]),
  (111,98478363965750941,[1259,1427,1493,1549,1571,1907,1973,2083,2389,2671,2689,3613,3691,4013,4289,5167,5419,5521,5647,5857,6173,7459,8387,9619,10867,11383,12203,17327,19379,20219,26597,30137,30713,32941,38047,50773,51973,65843,68501,79943,87649,109937,113921,127747,131969,140527,224113,264697,291043,842161,889001,890147,1823281,2043599,2411107,4138307,4309049,4373531,5103121,6787637,6829687,7503553,7855403,9021511,9577979,9860819,23288563,26274361,48557317,265100683]),
  (112,19182559946240569,[1259,1291,1459,1543,1627,1637,1699,1951,1973,2039,2273,2833,2837,2917,3083,3121,3947,4099,4391,5119,5501,6323,6793,7523,7879,8779,9857,10133,11083,14447,14767,15161,18397,20533,22877,31153,34667,43961,45247,46141,70139,73943,82457,155707,219491,265831,274423,301831,369331,509027,687499,907493,1791709,2286377,2567347,3215369,3457991,3537713,3798407,11073277,13038703,14096123,18919189,32465887,35464103]),
  (113,128626712407417247,[1733,1873,1913,2027,2371,2447,2531,2539,2753,3079,3539,4201,4423,4523,4793,4799,5101,5779,6469,7219,7607,8377,8747,8779,10433,10477,11113,11243,11399,20411,21163,24439,27673,36353,41621,44071,50123,50581,53087,92921,110069,131071,155083,188359,265567,274301,283949,446731,503803,713399,773117,806719,813863,992777,1149593,2231329,2392751,3118253,5923913,7568053,18403927,37164583,68709779]),
  (114,79017505670475503,[1259,1381,1531,1583,1627,1693,1697,1949,2131,2591,2789,2897,3863,4363,4967,5659,6983,7541,9811,11411,14401,15329,15383,16223,18617,23609,27277,27487,30853,36551,36833,49681,64007,65539,88069,93913,105883,106621,215893,278191,293831,455317,494873,588293,955777,1094791,1226611,1535603,1595381,2194939,2804917,4685713,6722239,7519009,12212939,14623319,17637031,25083941,32788361,42115637,76041961]),
  (115,293464161465135373,[1439,1549,1847,1873,2179,2557,2971,3607,4217,4583,5147,5393,5737,6101,6883,7103,7517,7559,8287,8447,9221,9467,10247,13903,14081,14369,14939,15671,18041,21559,22651,25189,28349,34157,34763,35227,51287,73363,75167,80021,107309,134087,139663,151903,159541,165653,196429,306121,318833,335719,394481,405239,937751,1174727,1595357,2305777,2825981,2977861,4778567,16717633,25282399,33922639,106436023,294210187]),
  (116,58904398834827743,[1259,1433,1439,1487,1601,1753,2111,2113,2729,2803,3373,3491,3613,3797,4079,4127,4517,4547,4951,5113,6571,7103,7283,7853,8329,8737,9161,10093,10463,11731,11987,12953,16747,22679,23053,28771,30319,31223,31907,44017,49433,53681,66337,67511,87251,88379,104491,116191,140053,156683,165523,170447,200297,234089,259019,288053,302507,306739,314707,508499,683503,725663,971309,1815599,1884221,2041783,2176883,2200307,2354797,2491001,2736637,3408679,4056623,5673959,9726137,10265923,11684311,127148201,132743467]),
  (117,125160515463958367,[1289,1319,1471,1531,1613,1693,1973,2143,2293,2417,2621,2657,2797,3331,3347,3413,3559,3833,3911,4493,4507,5333,5711,6029,6163,7937,9137,9649,10501,11831,11933,13121,20123,21929,22039,26041,29663,32789,35317,36341,37699,37811,38903,48989,49033,54139,57947,58211,72883,80447,81283,84347,95783,119047,147799,169777,189061,201947,260441,291041,357241,428173,476479,598099,795737,891551,1000721,1147229,2629973,2667263,3073799,3193903,4173973,4483093,4959719,6493913,6966341,9919379,13245391,13784257]),
  (118,181042197317796421,[1453,1801,2083,2347,2351,3061,3301,3517,4759,4919,5087,5381,6373,6997,7177,7963,9791,9851,11621,12379,13037,13457,16187,17203,27211,27967,29173,34693,38351,41897,42569,46687,48413,61861,73529,73643,73897,89633,102607,110083,133439,135211,141061,155599,220511,540101,708583,1076671,1437133,1707577,2357879,3521299,3626971,3911099,4528243,6055843,9665837,13904173,54513191,124867931]),
  (119,83673835565278157,[1321,1327,1381,1429,1439,1801,2027,2207,2663,2939,3023,3547,3767,3779,4831,4877,6067,6299,7103,7253,7517,7877,8821,9811,10627,11617,11807,12409,14029,14717,16547,16843,18061,20963,21193,22697,23369,23689,29587,34781,35407,37657,39229,41263,43711,48341,56857,60727,64453,70783,73651,90469,95441,135211,160681,282311,290317,431621,1689553,2087671,2435621,3769387,5178629,5342749,5975969,6197239,7916593,8395243,8674927,14235821,17891299,97886717,146712121]),
  (120,399081457010391689,[1297,1489,1607,1723,1753,1973,2039,2243,2273,2417,2647,2683,2767,2969,3163,3203,3797,3853,3917,4297,4597,5623,5743,6143,6691,9689,13219,13711,16567,16661,19949,27691,28921,31769,32957,34019,40163,40237,44351,45077,47543,48889,49031,49169,68399,71119,97283,104801,140053,226669,238423,287579,310439,478351,610579,628921,748541,827311,1409407,2340607,2525417,2534551,2547029,3218093,3461167,4719917,5857309,10151051,20774213,22556063,35634031,40975937,123395053,189640637,303895789,432690149]),
  (121,467250693994588501,[1297,1381,1493,1523,1549,1583,1597,1601,1709,1733,2417,2447,3089,3169,3457,4073,4127,4481,4591,6151,6689,8291,8447,8933,10091,12143,12377,12517,13697,17581,17939,18311,18919,21149,21977,22541,23143,24533,30539,34231,36109,43853,44641,56767,59443,60017,61169,87421,103889,108037,120671,124777,159589,160603,181751,273269,277097,308141,339539,378089,443759,1142017,1355311,1472893,1521293,1825183,2610901,2825939,2970689,3093527,4254949,7230131,15067187,24292819,35488757,37106371,51064417,53630783,80801353]),
  (122,80873624627234849,[1319,1493,1499,1889,2207,2237,2459,2543,2609,2719,3023,3373,3539,3583,3613,3671,4723,4861,4903,5021,5441,6203,6301,6701,6733,6907,6961,7727,8839,9431,9473,9857,10883,11827,12757,14669,14869,17383,18059,27061,29027,32869,38053,38861,39371,48271,56099,58699,95479,95891,112921,122597,130447,175327,182131,201947,244177,251353,283027,473971,588167,844601,877601,1004363,1008437,1053757,1180159,1426583,1538213,1780021,1818221,1909241,2185021,4096349,5632859,5784749,5954633,15540997,16292347,16655357,33934139,39868013,126907367]),
  (123,892327717188081079,[1279,1301,1361,1423,1451,1549,1783,1823,1867,1871,1999,2069,2213,2917,3209,3533,4027,4271,4481,4483,6007,6011,6217,8219,8867,13309,15289,16889,17599,21713,22147,22469,24229,27211,32401,33721,35521,35527,42023,46439,57131,58153,61129,63421,73331,79589,84827,90019,92669,96667,101693,151631,176921,209371,280061,454847,482957,549707,635413,721117,759691,808553,1019729,1044509,1085113,1403491,1433251,1522733,1929827,2131531,2149933,3351113,4124347,4210103,6083053,6132319,6548323,13100071,14882717,15536617,31333639,131363231])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_3_ok : checkChunk 103 123 certs_3 gaps_3 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_4 : List (ℕ × ℕ × List ℕ) := [
  (51233239,3,[2,3,3,7,79,5147]),
  (433833743402503,3,[2,3,23,43,1427,51233239]),
  (1059422001388912327,3,[2,3,11,37,433833743402503]),
  (265272871,6,[2,3,5,19,41,11351]),
  (249606659,2,[2,7,43,414629]),
  (1996853273,3,[2,2,2,249606659]),
  (1059422001388913567,5,[2,265272871,1996853273]),
  (4286981,2,[2,2,5,71,3019]),
  (366607465906577669,2,[2,2,37,13259,43579,4286981]),
  (733214931813155339,2,[2,366607465906577669]),
  (29573567,5,[2,11,31,103,421]),
  (733214931813156589,7,[2,2,3,443,739,6311,29573567]),
  (2738051,2,[2,5,5,7,7823]),
  (6177043057,5,[2,2,2,2,3,47,2738051]),
  (542411771944351871,7,[2,5,11,11,31,2341,6177043057]),
  (48397127281,11,[2,2,2,2,3,5,17,71,167071]),
  (54241177194435313,5,[2,2,2,2,3,3,43,181,48397127281]),
  (542411771944353131,2,[2,5,54241177194435313]),
  (238856843,2,[2,7,593,28771]),
  (340641864934963,3,[2,3,237689,238856843]),
  (882943713911424097,10,[2,2,2,2,2,3,3,3,3,340641864934963]),
  (1465963,2,[2,3,263,929]),
  (134441081,3,[2,2,2,5,191,17597]),
  (301148021441,6,[2,2,2,2,2,2,5,7,134441081]),
  (882943713911425367,5,[2,1465963,301148021441]),
  (23559881,13,[2,2,2,5,59,67,149]),
  (3623845327,3,[2,3,1597,378193]),
  (21743071963,2,[2,3,3623845327]),
  (1024528376045432807,5,[2,23559881,21743071963]),
  (5930219119987,2,[2,3,3,7,107,19991,22003]),
  (56918243113635227,2,[2,4799,5930219119987]),
  (1024528376045434087,3,[2,3,3,56918243113635227]),
  (1519283,2,[2,759641]),
  (2980707563031238363,2,[2,3,7,86011,543097,1519283]),
  (1064191,6,[2,3,5,19,1867]),
  (9159683491381,7,[2,2,3,5,167,859,1064191]),
  (19107099763020767,5,[2,7,149,9159683491381]),
  (2980707563031239653,7,[2,2,3,13,19107099763020767]),
  (36074594161,17,[2,2,2,2,3,3,3,3,3,3,5,11,53,1061]),
  (6557711875774903,3,[2,3,3,10099,36074594161]),
  (1141041866384833123,2,[2,3,29,6557711875774903]),
  (4270597697,3,[2,2,2,2,2,2,31,107,20117]),
  (1050567033463,3,[2,3,41,4270597697]),
  (1323714462163381,6,[2,2,3,3,5,7,1050567033463]),
  (1141041866384834423,5,[2,431,1323714462163381]),
  (93498382049591,7,[2,5,7,7,7,7,53,4297,17099]),
  (186996764099183,5,[2,93498382049591]),
  (191858679965761759,3,[2,3,3,3,19,186996764099183]),
  (1918586799657617591,13,[2,5,191858679965761759]),
  (123240581,2,[2,2,5,43,47,3049]),
  (1918586799657618901,6,[2,2,3,5,5,137,378779,123240581]),
  (1139675657,3,[2,2,2,7,83,359,683]),
  (17231895933841,23,[2,2,2,2,3,3,3,5,7,1139675657]),
  (482493086147549,2,[2,2,7,17231895933841]),
  (605046330029026447,3,[2,3,11,19,482493086147549]),
  (127955263,5,[2,3,563,37879]),
  (195050396527733,2,[2,2,179,2129,127955263]),
  (605046330029027767,3,[2,3,11,47,195050396527733]),
  (336152738637311,7,[2,5,7,7,71,63737,151597]),
  (2918478076849134103,5,[2,3,1447,336152738637311]),
  (114284459,2,[2,1223,46723]),
  (467880575147,2,[2,23,89,114284459]),
  (2918478076849135433,3,[2,2,2,779707,467880575147]),
  (1742731,3,[2,3,5,11,5281]),
  (179661624253,2,[2,2,3,11,11,71,1742731]),
  (561262914166373,2,[2,2,11,71,179661624253]),
  (1954317467127310787,2,[2,1741,561262914166373]),
  (55846644397,5,[2,2,3,43,113,199,4813]),
  (1954317467127312127,5,[2,3,3,7,29,61,157,55846644397]),
  (4207807301,2,[2,2,5,5,4133,10181]),
  (1180351752204137089,7,[2,2,2,2,2,2,2,3,17,97,443,4207807301]),
  (52082321327,5,[2,7,4001,929809]),
  (1180351752204138439,6,[2,3,163,23173,52082321327]),
  (2032409,3,[2,2,2,7,36293]),
  (512167069,2,[2,2,3,3,7,2032409]),
  (5121670691,2,[2,5,512167069]),
  (3100208729310593,3,[2,2,2,2,2,2,2,4729,5121670691]),
  (1153277647303540597,2,[2,2,3,31,3100208729310593]),
  (1153277647303541957,2,[2,2,7,199,379,457,13267,90073]),
  (402342697,5,[2,2,2,3,3,7,137,5827]),
  (75730551800129,3,[2,2,2,2,2,2,17,173,402342697]),
  (9087666216015481,14,[2,2,2,3,5,75730551800129]),
  (418032645936712127,5,[2,23,9087666216015481]),
  (324339923543,5,[2,347,1367,341879]),
  (418032645936713497,5,[2,2,2,3,3,3,3,3,3,13,17,324339923543]),
  (4264779293,2,[2,2,19,79,710323]),
  (449260380283207,3,[2,3,97,181,4264779293]),
  (1031501833130243273,6,[2,2,2,7,41,449260380283207]),
  (5326523,2,[2,1237,2153]),
  (10653047,5,[2,5326523]),
  (1031501833130244653,2,[2,2,11,17,191,677737,10653047]),
  (1667623,3,[2,3,11,11,2297]),
  (1977800879,13,[2,593,1667623]),
  (34241741774560403,2,[2,17,337,1511,1977800879]),
  (3492657661005161107,22,[2,3,17,34241741774560403]),
  (3492657661005162497,3,[2,2,2,2,2,2,2,2,2,2,2,7,11,439,547,5087,18131]),
  (3006529,13,[2,2,2,2,2,2,3,7,2237]),
  (192417857,3,[2,2,2,2,2,2,3006529]),
  (3431657795858378003,2,[2,7,263,1693,2861,192417857]),
  (1446509,10,[2,2,7,19,2719]),
  (2893019,2,[2,1446509]),
  (3431657795858379403,2,[2,3,7,383,2417,30509,2893019]),
  (301797071,11,[2,5,97,241,1291]),
  (396907571,2,[2,5,31,73,17539]),
  (2635281932481539903,5,[2,11,301797071,396907571]),
  (686085899,2,[2,17,43,469279]),
  (2635281932481541313,3,[2,2,2,2,2,2,31,827,2341,686085899])
]

set_option maxHeartbeats 0 in
private def gaps_4 : List (ℕ × ℕ × List ℕ) := [
  (124,1059422001388912327,[1319,1907,1987,2521,2791,2797,2963,3373,3463,4073,4871,5779,5813,5867,6301,7127,7741,7937,8539,11447,11821,12637,12799,14887,16319,19861,21017,25657,30467,30539,31379,39623,51031,51577,52733,59393,66301,78977,86297,134087,153271,161233,167911,206783,250741,309779,485171,641203,744823,1284007,1854659,2935453,2955097,3643147,3688637,3727693,3957829,4892579,9806171,10330391,11199841,14738369,15206057,15401311,18820063,61442159,61925893,96149629,901182077]),
  (125,733214931813155339,[1361,1427,1471,1553,1777,1879,1993,2423,2531,2549,2687,2693,2803,2927,3011,3541,3967,4507,4691,5233,5563,5743,5851,6151,7253,8627,11171,11657,12487,15287,15427,19853,25801,28307,29663,35969,47947,59093,65101,73681,125201,128657,238363,292081,306643,326563,346133,382519,391801,594037,623683,1121509,1133971,1636669,1863559,2651729,2762297,3272491,4038487,4102409,4818521,6395237,11637289,13771837,22980193,170546809]),
  (126,542411771944351871,[1259,1297,1307,1381,1409,1451,1487,1621,1637,1789,1907,1931,2027,2099,2281,2357,2381,2399,2551,2843,3121,3659,3821,4201,4289,4391,5167,6361,7001,7759,8573,11489,12907,14243,14759,19709,25229,33863,40063,46187,47057,49831,55009,66943,70321,84391,85691,86861,87049,137573,144961,170213,184957,219523,234977,241249,245591,312517,374347,383393,467641,725749,1025047,1062293,1318073,1928539,2482093,2560339,2641277,3498947,3788413,3904897,5347777,6676123,11848027,18290513,22631849,34874431,36274187,44569111,68801851,84668431,122476037,231739883]),
  (127,882943713911424097,[1277,1301,1381,1427,1447,1451,1471,1543,1549,1637,1831,2617,2657,2843,3271,3919,4523,4597,4909,5581,6089,6427,6473,7829,8179,9281,11131,11617,11839,12011,12377,14731,14741,15271,15907,17981,18251,24413,25819,29077,29723,30103,31973,36083,38569,39791,45179,46867,49207,49627,50033,52721,58271,76541,104479,154157,242533,488459,672341,789097,939119,992903,2053627,2508277,2753137,3145823,10474523,11166061,15235153,15780073,17658833,21253663,24897721,26719493,133163497,266241601]),
  (128,1024528376045432807,[1297,1447,1451,1487,1531,1699,1871,1987,2221,2281,2467,2903,3049,3557,3671,3889,4013,5393,6491,7607,7853,8699,10289,10847,13799,15541,15913,19681,21341,22853,23677,23801,25951,26683,30293,49697,50033,57223,62633,77419,86689,89119,105883,113233,121229,153841,161869,227497,291853,421907,449093,872671,1018007,1177859,1189453,2078117,4052911,4652353,4927547,5704187,5925841,7985647,9076033,10466363,14421317,40221773,42426613,200012233,234896527,474815983]),
  (129,2980707563031238363,[1279,1429,1433,1471,1709,1741,1753,1777,1889,2129,2203,2647,2797,3217,3313,3347,3527,3607,3613,4283,6553,7019,10847,12037,12163,14243,15073,19387,19699,20233,22391,24019,24517,34213,38653,39133,41813,46309,49639,59219,64433,78737,78853,88807,91159,130343,135391,141257,151939,192613,207953,256723,272417,299731,407573,411709,471101,524591,700471,3131017,3747703,4471007,5018219,5480947,6955589,7249841,10799083,11202871,13090669,14042773,18288191,32361283,42526777,50386943,77795617,106604699,525566401,681866959]),
  (130,1141041866384833123,[1259,1373,1451,1597,1693,1723,1747,1951,2311,2503,2579,2689,3169,4733,5099,5693,5981,6143,6221,6317,6971,7879,9173,9257,9421,10247,10391,10487,10723,15787,21557,22861,25633,25747,26839,26927,27197,28591,33023,40829,43961,44273,47701,47807,51539,75041,124121,145433,166247,173219,229613,240437,262739,362069,523597,589529,738547,907457,2620661,2740987,4356217,6651319,6740807,7908029,10397087,13899401,34550927]),
  (131,1918586799657617591,[1259,1289,1303,1451,1783,1823,1867,2081,2113,2161,2207,2371,2521,2617,2903,2953,3313,3677,3701,3923,4241,5023,5479,6011,6217,7523,7547,7817,8669,8707,9781,12517,12539,13877,17387,30727,32057,32411,33151,39733,44267,54151,75193,83389,85091,92009,160591,177811,198929,283669,498119,602111,640933,648449,810871,943277,1186931,1204279,1244233,1675393,1822241,1837397,2778067,3157111,4731973,6026071,7482287,10068623,21219437,21645817,23128013,24161651,25409899,29501597,30938003,67217603,119621387,137369657,178171993,380130547]),
  (132,605046330029026447,[1259,1283,1487,1549,1657,1699,1823,1847,1993,2129,2141,2153,2203,2237,2531,2549,2689,2837,2969,3083,3121,3307,3371,4283,4591,5623,5701,6133,6329,6427,6577,6803,9371,9679,13291,13913,14249,17573,18679,18973,19699,20323,23629,27893,28843,29173,34703,37217,37871,38557,44909,54181,60869,62753,66457,75641,78797,115363,154079,183587,209159,221497,240041,259033,260747,320387,353797,1451717,1566571,3834703,4224331,4946003,6008369,6034037,6377177,23733811,24479293,26242817,82784389,105926453]),
  (133,2918478076849134103,[1283,1327,1373,1669,1889,2053,2069,2251,2377,2411,2423,2713,2833,3251,3389,3457,3559,4093,4201,5479,5569,5717,5861,6079,7699,8923,10739,12613,13469,14387,15331,16319,18973,20071,30253,30643,34757,38287,41341,43793,52181,70529,87697,89317,89381,103141,108161,148991,160009,195277,197419,231001,340387,382601,430511,485729,867719,954007,1204883,2630609,3178103,3616231,5542777,6396191,7604939,10223347,12949439,15089201,17680549,29403401,33458671,41448107,42178733,43658947,44364157,52631603,274159181]),
  (134,1954317467127310787,[1279,1327,1399,1427,1543,1579,1709,1747,1801,1831,1867,1987,2083,2281,2309,2357,3041,3253,3259,3457,3463,3541,3617,3847,3863,3923,4111,4127,4243,4349,4759,4987,5081,5417,6131,6203,6329,7817,8893,9463,9613,10223,10739,11159,11783,13729,13807,15427,15473,15797,18787,21089,29959,35111,36599,41227,49429,53003,73771,79939,81083,82837,93703,94543,95479,107671,124907,150473,176933,196033,210967,238853,252457,307471,323419,409477,411577,507713,844153,848851,1080073,1181981,1270433,1688803,2196289,4233539,8256139,14799487,14815403,19264561,19919989,21497429]),
  (135,1180351752204137089,[1381,1433,1531,1607,1759,1831,1913,1997,2293,2351,2857,3019,3167,4073,4889,5107,5437,6481,7219,7489,8087,9241,9323,11071,12601,14243,14717,15107,15679,16937,17707,18671,19603,24071,24197,25799,26107,31267,32261,32749,35591,37039,38699,47947,60793,64579,90437,115783,130439,166741,179819,238529,257953,259271,264167,502613,522479,529343,576019,631507,1004371,1123909,1310077,1848859,1990277,3725923,4267657,4317409,4836947,5065547,5628839,8978129,10680731,11064407,11364581,13996481,15529607,15821257,16486751,17350061,19463641,32389391,54698593,93174479,216192971,617218169,711083179]),
  (136,1153277647303540597,[1319,1471,1523,1607,1979,2381,2797,2843,2909,2957,3299,3347,3917,4261,4657,5021,5099,5153,5573,6271,6691,6703,7487,8677,11987,19373,19577,19687,19913,21587,23857,25261,28571,30139,54083,57853,59107,69653,80329,87083,90373,117353,123397,136337,146221,150827,174679,193513,243673,244889,257989,278063,349337,430009,455461,671257,1092373,1196201,1715039,2690201,2797057,2881409,3161693,3497003,3720571,4346561,4444621,5016439,5567329,6729427,15206123,15676819,16386179,20160781,25064311,26833049,121925911,294026459,500650477]),
  (137,418032645936712127,[1277,1283,1381,1777,2081,2141,2203,2377,2411,3049,3137,3313,3391,3457,3527,3907,4139,4153,4373,4493,4591,5021,5659,7229,7433,7723,8287,8647,8677,8699,9007,9551,9901,11813,11897,12721,13907,16187,21317,26297,29917,30119,34543,36137,46411,51503,53353,57587,61961,67399,69941,71597,73897,84533,93097,106103,106787,108457,115163,116113,132383,146617,150383,151871,174571,225529,237673,251789,279109,357169,417617,439289,447019,497411,506629,509557,515677,532283,746531,859751,1048129,1809911,3790543,3833069,5452033,6148141,7376849,7768601,9026449,9648481,10508299,12254189,16982299,25315781,25482463,28245397]),
  (138,1031501833130243273,[1303,1367,1549,1559,1609,1777,1831,1861,2063,2239,2381,2417,2423,2441,2557,2683,2689,2731,3067,3359,4127,4483,4813,5503,6337,6637,7603,9833,11251,13099,13337,14479,14767,16871,19267,20663,21059,27967,39727,42299,62723,83207,101533,120739,130829,138433,147011,192091,206123,233969,258967,260857,288577,288929,321301,372817,505781,573497,609143,629311,665053,826379,1010623,1012399,1012519,1029349,1063379,1123483,1270391,1447913,1699703,2019769,2254657,2596739,2726303,4229429,5070817,6227471,11487403,30320071,47264597,136146463,369916423]),
  (139,3492657661005161107,[1483,1621,1667,1867,1871,2069,2143,2269,2389,2399,2543,2927,2939,3163,3167,3571,3673,4507,5227,5419,5923,6047,6067,6823,7247,9547,11719,12601,13037,13697,16063,16411,16979,20011,24517,26713,88129,94687,96799,114377,114883,133733,146669,154943,193763,222367,232451,235901,241303,257561,290113,360827,371851,482789,501703,577919,695111,785203,851033,1005679,1161493,1434397,1618373,3535403,3679789,4465369,4478843,4954751,5139811,5404897,6430667,9553769,10596277,14865377,15564751,88167203,96220889,97007447,487560461]),
  (140,3431657795858378003,[1277,1279,1283,1303,1423,1429,1459,1481,1597,1627,1801,1831,1847,1873,1889,1993,2027,2083,2129,2333,2503,2659,2753,2819,3307,3313,3449,3739,3767,4691,4861,4987,5441,6353,6451,6521,8237,10091,10159,11257,16573,17627,18119,19751,22003,26111,26647,27103,37273,40519,41161,43487,46643,47459,49193,50363,71171,85103,85451,93241,94057,116243,178939,213887,279641,293651,301577,307091,995903,1168711,1187411,1217297,1218601,3337501,3388657,4039067,4597807,6961309,10092967,13824379,17880827,21462781,24609271,29191291,78963371,142685603,304352063]),
  (141,2635281932481539903,[1423,1637,1693,1811,1871,1979,2137,2347,2477,3181,3191,3217,3947,3967,4099,4159,4517,4657,4789,5939,6143,6229,6311,6359,6689,7211,7547,8101,8429,8527,8581,8609,9011,10061,10433,21163,24763,26423,28123,28409,29921,32213,35533,38783,39857,42863,45481,46901,51517,59113,60317,62603,88339,109141,120917,121967,131947,216523,237977,293863,656347,693403,1012573,1337603,1413677,1426393,1943419,2322767,3276479,5552713,21052081,21993703,30875773,54033389,55016623,137674613,302711093])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_4_ok : checkChunk 124 141 certs_4 gaps_4 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_5 : List (ℕ × ℕ × List ℕ) := [
  (640695049,13,[2,2,2,3,7,17,19,11807]),
  (9984196949838014041,7,[2,2,2,3,5,5557,23369,640695049]),
  (61259851,3,[2,3,3,5,5,136133]),
  (9984196949838015461,2,[2,2,5,89,241,379927,61259851]),
  (4384951,6,[2,3,5,5,23,31,41]),
  (201707747,2,[2,23,4384951]),
  (30256162051,10,[2,3,5,5,201707747]),
  (2195871217013377,11,[2,2,2,2,2,2,2,3,3,3,3,7,30256162051]),
  (4606937813294064947,2,[2,1049,2195871217013377]),
  (40089319,3,[2,3,463,14431]),
  (228009601,11,[2,2,2,2,2,2,2,3,3,3,5,5,7,13,29]),
  (4606937813294066377,11,[2,2,2,3,3,7,40089319,228009601]),
  (12899138381,2,[2,2,5,19,839,40459]),
  (4253027105513399527,3,[2,3,3,41,446767,12899138381]),
  (6724439,7,[2,7,480317]),
  (10328453,2,[2,2,17,67,2267]),
  (1301385079,3,[2,3,3,7,10328453]),
  (4253027105513400967,3,[2,3,3,3,3,3,6724439,1301385079]),
  (7341904723,2,[2,3,19,1579,40787]),
  (9808299410025809701,10,[2,2,3,3,5,5,7,53,4001,7341904723]),
  (7533689,3,[2,2,2,659,1429]),
  (9808299410025811151,7,[2,5,5,107,409,594989,7533689]),
  (27356657191,6,[2,3,5,43,61,347651]),
  (43247045086964261,2,[2,2,5,79043,27356657191]),
  (16952841674089990313,3,[2,2,2,7,7,43247045086964261]),
  (6740443,13,[2,3,3,3,124823]),
  (67404431,29,[2,5,6740443]),
  (184418523217,7,[2,2,2,2,3,3,19,67404431]),
  (16952841674089991773,6,[2,2,3,43,178151,184418523217]),
  (13571641,7,[2,2,2,3,3,5,37699]),
  (11246248887779,2,[2,414329,13571641]),
  (13193289465222402713,3,[2,2,2,11,13331,11246248887779]),
  (8021053,2,[2,2,3,3,3,13,29,197]),
  (192505273,5,[2,2,2,3,8021053]),
  (729092461,17,[2,2,3,5,1663,7307]),
  (13193289465222404183,5,[2,47,192505273,729092461]),
  (5037181,2,[2,2,3,5,37,2269]),
  (3526026701,3,[2,2,5,5,7,5037181]),
  (21727376531563,2,[2,3,13,79,3526026701]),
  (86909506126253,2,[2,2,21727376531563]),
  (19732977184977996157,2,[2,2,3,3,7,17,53,86909506126253]),
  (2735809,11,[2,2,2,2,2,2,3,14249]),
  (2518903,3,[2,3,3,139939]),
  (15113419,2,[2,3,2518903]),
  (661558843535537,3,[2,2,2,2,2735809,15113419]),
  (19732977184977997637,2,[2,2,7457,661558843535537]),
  (4248131,2,[2,5,17,24989]),
  (15728509,6,[2,2,3,3,359,1217]),
  (7562321651334729221,2,[2,2,5,5659,4248131,15728509]),
  (486135581,2,[2,2,5,7,71,48907]),
  (1751801,3,[2,2,2,5,5,19,461]),
  (518533097,3,[2,2,2,37,1751801]),
  (7562321651334730711,3,[2,3,5,486135581,518533097]),
  (358311479,7,[2,7,37,691721]),
  (24009735584833,5,[2,2,2,2,2,2,3,349,358311479]),
  (27920969531073465367,3,[2,3,13,17,877,24009735584833]),
  (519882611,2,[2,5,13,17,235241]),
  (221469992287,3,[2,3,71,519882611]),
  (27920969531073466867,3,[2,3,3,19,449,821,221469992287]),
  (6565739,2,[2,31,105899]),
  (86154163297,7,[2,2,2,2,2,3,41,1823,12007]),
  (6787988999657777797,6,[2,2,3,6565739,86154163297]),
  (545730312607,3,[2,3,809,1321,85109]),
  (6787988999657779307,2,[2,53,271,433,545730312607]),
  (8765511847,7,[2,3,7,13,13,101,12227]),
  (1003738761599971,2,[2,3,5,11,347,8765511847]),
  (25942632032312850467,2,[2,12923,1003738761599971]),
  (2058713,3,[2,2,2,257339]),
  (41775404197,34,[2,2,3,19,89,2058713]),
  (25942632032312851987,3,[2,3,3,3,3,3,13,227,433,41775404197]),
  (67275457,5,[2,2,2,2,2,2,3,31,89,127]),
  (17678654157568189057,7,[2,2,2,2,2,2,2,3,17,359,112129,67275457]),
  (228857743,3,[2,3,3,149,85331]),
  (8238878749,6,[2,2,3,3,228857743]),
  (86660069399844071,17,[2,5,13,80911,8238878749]),
  (173320138799688143,5,[2,86660069399844071]),
  (17678654157568190587,5,[2,3,17,173320138799688143]),
  (1215587,2,[2,263,2311]),
  (77314871,14,[2,5,29,266603]),
  (20313851197465407889,7,[2,2,2,2,3,3,19,79,1215587,77314871]),
  (1739276911,6,[2,3,3,5,7,19,145303]),
  (20313851197465409429,2,[2,2,13,1013,221723,1739276911]),
  (13626997,2,[2,2,3,17,67,997]),
  (50548709,2,[2,2,7,131,13781]),
  (2295171916848380837,2,[2,2,7,7,17,13626997,50548709]),
  (18361375334787046697,3,[2,2,2,2295171916848380837]),
  (1330337,3,[2,2,2,2,2,7,5939]),
  (150149815843,3,[2,3,13,1447,1330337]),
  (72862600534869239,19,[2,242633,150149815843]),
  (1020076407488169347,2,[2,7,72862600534869239]),
  (18361375334787048247,3,[2,3,3,1020076407488169347]),
  (218134177,5,[2,2,2,2,2,3,13,277,631]),
  (54145919241596772721,7,[2,2,2,2,3,3,5,13,193,313,439,218134177]),
  (10358641,11,[2,2,2,2,3,3,5,14387]),
  (54929863,6,[2,3,3,13,234743]),
  (54145919241596774281,33,[2,2,2,3,5,13,61,10358641,54929863]),
  (99298447,3,[2,3,13,19,67003]),
  (77849982449,6,[2,2,2,2,7,7,99298447]),
  (92489057256472962493,2,[2,2,3,11,19,307,1543,77849982449]),
  (236238493,5,[2,2,3,7,983,2861]),
  (8511024829,2,[2,2,3,31,97,149,1583]),
  (92489057256472964063,5,[2,23,236238493,8511024829]),
  (182227501,2,[2,2,3,3,5,5,5,5,7,13,89]),
  (2435998177,11,[2,2,2,2,2,3,3,127,66601]),
  (82823938019,2,[2,17,2435998177]),
  (120742393985450084153,3,[2,2,2,182227501,82823938019]),
  (5804737,10,[2,2,2,2,2,2,3,7,7,617]),
  (133337600831,7,[2,5,7,31,661,92959]),
  (120742393985450085733,5,[2,2,3,13,5804737,133337600831])
]

set_option maxHeartbeats 0 in
private def gaps_5 : List (ℕ × ℕ × List ℕ) := [
  (142,9984196949838014041,[1303,1571,1877,2087,2141,2251,2473,2647,2729,2731,2819,2909,3881,4073,4259,4441,4523,4831,5179,5591,5923,6203,6263,6551,6971,8179,9811,14519,14767,17519,17791,18077,20743,22229,25939,27061,39623,40361,44017,47659,54401,60089,89977,93761,108011,119953,135727,136979,139169,152681,153457,176887,205031,294641,397541,407971,548039,800521,857897,932951,944887,952583,1033567,1801091,2246831,2261863,2671987,3463307,4017857,4149713,5977031,6363911,6867043,7783309,10350979,10358783,10461223,16469807,17235661,18609473,22466711,26714161,50330029,76481659,88392901,89738861,373301009]),
  (143,4606937813294064947,[1321,1619,1823,1889,1979,2099,2287,2339,2503,2633,2927,3011,3371,3557,4243,4327,4603,4877,5077,5087,5273,5527,6211,6397,6871,7283,7901,8293,9221,11527,13327,14389,14827,15443,16421,17483,17863,19259,21649,22549,23357,26407,28607,33827,38891,43177,49547,49559,52121,54673,63347,73009,73607,109367,116681,117259,138373,153469,179549,203771,222913,243553,371027,396197,505969,546233,761477,1106957,2483161,2675483,3411901,5098981,6344227,11030707,15538157,33569729,62610749,117931549,124245239]),
  (144,4253027105513399527,[1283,1399,1553,1583,1693,1787,1913,1933,2069,2081,2417,2687,2699,2971,3163,3167,3461,3533,3593,3617,4019,4091,4157,4201,5683,6217,7237,7949,8117,8623,13781,13933,14797,17431,18787,20663,21751,23899,24889,25639,28201,30427,33577,36847,42331,45631,52181,56099,62971,64661,69457,74903,78179,82469,84653,86269,91297,105619,135463,230291,259033,346793,402847,451621,452443,555293,1077301,1256303,1413751,1602397,1626197,1667917,1888841,2496757,3328979,5325847,6038311,6935363,7320199,8110489,8872459,12625853,12667093,31429973,38708113,50760289,130600447]),
  (145,9808299410025809701,[1259,1283,1301,1303,1667,1669,1723,1987,2003,2129,2251,2377,2473,2837,2963,3019,3119,3257,3331,3449,3847,3853,3947,4013,4129,5981,6079,7411,7481,7639,7823,8017,8111,8293,8969,9067,10607,10709,11159,11617,12119,13669,15493,17903,19447,19777,23339,24659,25183,26701,28759,31189,67757,68207,90401,92821,111697,124771,155671,167261,179357,191911,197831,205391,224603,234029,259631,294529,305297,379081,468113,474737,516377,902753,1213189,1356763,1793507,2624179,2940061,3472993,3716429,5258173,7777009,8137867,8709317,9273289,9879787,41683013]),
  (146,16952841674089990313,[1307,1319,1427,1459,1759,1787,1801,1823,1993,2129,2549,2699,2713,2767,2927,3323,3391,3433,3541,4111,4261,4297,4397,4877,4973,8527,9479,9511,10037,10211,10651,10687,11443,12479,12739,14779,15061,16273,18397,19709,19919,21817,23813,44389,46589,51197,55823,68611,71191,74609,77447,86249,102593,104231,126151,161611,198733,377059,520193,540389,543259,567493,583459,587107,679487,680123,690467,774289,1214417,1643231,1672849,1700077,1896593,2692871,3159313,3939071,5242217,12357151,18334133,29747173,39678797,110394743]),
  (147,13193289465222402713,[1289,1303,1409,1451,1499,1549,1583,2351,2383,2963,3359,4357,4643,5641,6803,6833,7207,9533,10181,10259,10729,13591,15287,15889,16741,17167,18911,19417,20051,24007,25693,28843,30137,30509,31327,38593,41579,42767,44111,45869,47269,51421,55001,57737,58243,61837,70489,74707,80473,91079,104761,107227,116437,122321,122443,128321,136237,186343,210487,214069,219851,235793,286831,293467,340583,579571,747073,804553,827063,970817,1502563,1941509,1969111,3166171,3555157,5450903,9915329,11903413,11973683,12453967,116582833,806531339]),
  (148,19732977184977996157,[1297,1361,1471,1597,1669,1801,1823,1949,1987,2083,2207,2339,2887,2909,3163,3209,3539,3607,4157,4787,4957,5743,5749,6659,6673,6899,6947,7589,7753,7963,8011,9551,9661,9803,12979,13187,13681,14243,15139,23671,26947,28069,29063,32783,40387,49139,56597,57301,59107,63281,68483,72739,82757,85931,88423,108863,109433,115201,117571,145661,152851,185707,187069,205549,275719,375233,389399,409333,435451,493793,504991,713281,763883,908581,974761,1506473,1577299,1705331,1802293,1807711,1885943,2615177,3116657,4454207,5022509,6700879,7893649,8710747,8734511,10148441,22084813,30256829,35170561,57931961]),
  (149,7562321651334729221,[1259,1579,1627,1723,1831,1913,2267,2503,2731,2767,2999,3259,3329,3457,3613,3617,3691,3803,5297,5531,5779,6037,6599,6977,7523,8297,8573,8609,9133,9241,9413,10093,10163,11299,11633,12143,14327,14419,15887,16217,16223,17231,17551,18413,19417,21683,26357,30859,31607,36137,36943,40189,61169,79319,80789,127873,134581,136559,157931,158227,175267,188323,274213,282253,290137,338531,348629,415697,419803,544631,627119,948349,1155689,1291967,1603711,1692283,2073937,2104061,2239141,3235369,3326023,3529177,4263289,4599677,8954447,8997649,11340349,19003001,22900991,22910843,24773257,24782273,26109073,59977451,85412863,149729729,286422839,2573059859]),
  (150,27920969531073465367,[1361,1471,1483,1489,1759,2269,2273,2287,2417,2459,2693,2719,2729,2753,2857,3019,3119,3137,3533,3643,3793,3881,4261,4283,4789,4813,5021,5591,5693,6367,6673,6823,8377,8747,9733,10723,11783,12401,13751,16651,17029,17579,17923,18859,19009,19489,23071,25031,25037,29723,43499,53639,71933,85451,96643,97303,165617,170759,184157,187367,204023,224813,236107,241643,258527,290879,312161,313477,489913,613699,680443,890887,1341701,1455983,1587007,1612451,2295691,3989003,4285447,4289101,5222879,11397241,13683031,14170841,17969257,18035879,19464131,21095773,41424041,50589269,61754653,167136311]),
  (151,6787988999657777797,[1321,1367,1451,1693,1697,1861,1951,2063,2069,2113,2129,2153,2243,2377,2381,2677,2897,3023,3527,3659,3929,4889,4931,5779,5807,5821,6211,8009,8123,8231,8293,8663,10163,12107,12967,13697,15199,15643,15889,17291,17627,17657,18061,19273,21517,22367,25031,25873,26489,30137,30911,31547,32083,34183,37861,39619,44257,46691,49549,56479,60509,61471,67213,86981,102677,104761,109481,110437,122741,128399,140659,145361,171079,178691,188107,208253,214853,240203,362161,395069,452171,517553,759553,918913,1103587,1164587,1361357,1914131,2621789,3721117,3879943,4311121,5543099,6078899,6788447,31282319,33397249,62607833]),
  (152,25942632032312850467,[1283,1297,1303,1321,1429,1447,1481,1483,1487,1511,1601,1709,2027,2207,2281,2729,2819,2999,3271,3347,3413,4397,4451,4931,5167,5171,5333,5419,5683,6011,6047,6271,7057,8317,12809,14321,16487,18199,18289,19181,23539,25577,29231,29873,35461,44129,48371,50263,51991,56467,60539,94529,124181,128461,128591,135599,141917,152147,193381,200153,216421,282377,299569,313909,384509,436291,444293,516199,575203,737591,923449,1105217,1197277,1396013,1625759,1882963,2949629,3084377,4122997,6552773,8107577,8282629,8329423,13187633,19482083,23787091,38230307,43113583,187457497,264839261]),
  (153,17678654157568189057,[1291,1439,1471,1571,1831,1877,1993,2003,2141,2213,2423,2539,2549,2677,2957,3301,3359,3457,3491,3547,3833,3917,4049,5021,5417,5791,5869,6277,6317,6373,6911,7537,7927,8291,10067,10079,12071,12911,13687,13873,14009,14401,14621,18229,18517,20399,27583,30293,30403,31699,34963,49787,50287,61673,63809,75269,83873,102677,110821,114467,126107,136399,178831,192091,204931,266239,316051,339331,341059,351731,374981,399283,435187,492103,661513,751463,805403,868891,1394539,1647497,1806041,2244719,2702107,2904353,2935189,4730897,5085319,5361641,6234133,6496279,6541937,8036527,10803851,12152563,19978613,20003869,33624373,41714599,49294961,77793091,266955053]),
  (154,20313851197465407889,[1429,1493,1499,1567,1697,1777,1999,2003,2011,2213,2269,2287,2309,2341,2351,2693,2707,2857,3301,3697,4091,4093,4519,4663,5281,8539,9677,14879,18089,18899,26801,26981,29683,30493,33713,35731,37159,38317,41389,44789,46199,54541,54617,61651,67679,84431,88883,99581,115153,122471,210461,223711,262709,319129,367369,413429,475051,535919,593059,641633,695687,886043,1040327,1295293,2009243,2235803,2504687,3384727,4559447,5439613,6444043,9242587,13794587,19299103,26087177,27055781,31118033,35064011]),
  (155,18361375334787046697,[1283,1303,1307,1321,1489,1553,1627,1699,1949,2377,2683,2801,3023,3119,3581,4391,4993,5381,5417,6203,7549,8053,8087,8263,9817,10039,10181,10513,11329,12277,15497,16631,16741,16811,17383,20681,21061,21317,21577,27847,29881,30869,32779,34057,36739,38609,59197,61687,71387,75659,77153,80309,80683,82307,93463,101749,122849,125687,138797,148411,208511,232207,239893,247381,248903,252029,276821,375259,442837,515149,582719,774583,923177,1132601,1360309,1768343,2040781,3491029,3731909,4271039,5692007,9923791,10477367,12423539,12812347,17667239,17851283,81875083,115128217,240725279]),
  (156,54145919241596772721,[1303,1307,1321,1373,1429,1451,1523,1549,1697,1777,2003,2053,2113,2699,2797,3019,4019,4049,4391,4663,4969,5039,5743,6763,6997,7127,7523,8527,8731,11261,12923,14827,14851,14983,16087,16339,16831,17401,19777,26921,28513,31091,31319,37591,46933,54367,54421,54517,58199,62723,63601,75527,85081,85711,88793,122039,128659,157103,200699,250813,255179,304457,336887,357073,375257,422363,468667,483467,495377,566563,641437,974879,1060303,1338551,1780301,2164583,2208467,3535927,4244027,4727939,5422883,5528641,10499219,12577303,18168013,25248343,29136343,36856913,785533849]),
  (157,92489057256472962493,[1319,1381,1423,1481,1579,1609,1759,1783,1877,2003,2017,2137,2777,2791,3637,4019,4877,5581,5827,6197,6829,7253,7583,7723,7907,7993,8681,10631,10847,11161,11353,11489,12007,12911,13649,14207,18401,19501,21727,23719,39659,43291,50387,54371,59509,71551,90379,98737,124721,128203,167051,171403,188407,197699,225919,307033,341293,388163,591973,826169,950689,1099711,1274381,2014097,3126979,3548407,4218989,5831909,5932943,7031621,8504759,17008393,24005027,59097127,61583867,69740683,1225185697]),
  (158,120742393985450084153,[1301,1327,1439,1483,1549,1621,1627,1721,1811,1873,2039,2099,2161,2251,2543,2837,3067,3163,3229,3343,3391,3527,3739,4019,5023,5639,6029,6961,7499,7727,8461,8669,8677,8963,9013,9181,9511,9901,10253,10499,14923,16139,17837,18521,20201,23311,23719,25703,27017,28027,38971,41389,54367,59341,59957,60259,67979,84827,86711,131701,155581,191047,283369,288467,358447,366343,390209,410149,581941,794089,834439,1859489,1913063,2022641,2197463,2419621,2890397,2909461,3118411,4216073,5396933,5471933,5590699,5744741,6009571,8500757,9214687,9446897,10012001,10943321,12906577,34853591,42260753,71733097,75876133,451322269])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_5_ok : checkChunk 142 158 certs_5 gaps_5 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_6 : List (ℕ × ℕ × List ℕ) := [
  (281213633,3,[2,2,2,2,2,2,7,627709]),
  (4867361419980797,2,[2,2,11,393373,281213633]),
  (103742941305470707259,2,[2,10657,4867361419980797]),
  (160113850693,2,[2,2,3,191,193,283,1279]),
  (103742941305470708849,3,[2,2,2,2,59,379,1811,160113850693]),
  (26148638358841,13,[2,2,2,3,5,109,26711,74843]),
  (23690666353109947,2,[2,3,151,26148638358841]),
  (48186815362225632199,3,[2,3,3,113,23690666353109947]),
  (620611518577,5,[2,2,2,2,3,7,1979,933329]),
  (2482446074309,2,[2,2,620611518577]),
  (48186815362225633799,17,[2,31,313081,2482446074309]),
  (1569793,5,[2,2,2,2,2,2,2,2,2,2,3,7,73]),
  (1685957683,2,[2,3,179,1569793]),
  (128155882324029126377,3,[2,2,2,47,6073,33289,1685957683]),
  (328344217141,2,[2,2,3,5,31,41,2069,2081]),
  (128155882324029127987,11,[2,3,11,977,6053,328344217141]),
  (63761959,7,[2,3,3,3,13,61,1489]),
  (181686709,2,[2,2,3,3,7,7,127,811]),
  (3997107599,11,[2,11,181686709]),
  (37000050532982734598617,7,[2,2,2,3,23,263,63761959,3997107599]),
  (129771731,2,[2,5,11,277,4259]),
  (328582022893,2,[2,2,3,211,129771731]),
  (37000050532982734600237,2,[2,2,3,47,59,271,12487,328582022893]),
  (87953146031629255873,7,[2,2,2,2,2,2,3,11,97,773,2377,9623,24281]),
  (2168917,2,[2,2,3,61,2963]),
  (43976573015814628751,7,[2,5,5,5,5,11,3571,412939,2168917]),
  (87953146031629257503,5,[2,43976573015814628751]),
  (152270002826503,3,[2,3,11,29,137,617,941167]),
  (913620016959019,3,[2,3,152270002826503]),
  (37700314385489916706517,2,[2,2,67,107,1439,913620016959019]),
  (1072457,3,[2,2,2,7,11,1741]),
  (24702974539,2,[2,3,11,349,1072457]),
  (2127077092388282369,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,23,457,24702974539]),
  (37700314385489916708157,6,[2,2,3,7,211,2127077092388282369]),
  (61787993,3,[2,2,2,7,151,7307]),
  (127494797,5,[2,2,11,11,13,23,881]),
  (1784927159,7,[2,7,127494797]),
  (9000086373754268790523,3,[2,3,7,29,67,61787993,1784927159]),
  (36000345495017075162093,2,[2,2,9000086373754268790523]),
  (22321487,5,[2,11,61,16633]),
  (4893067,2,[2,3,3,23,53,223]),
  (313156289,3,[2,2,2,2,2,2,4893067]),
  (18000172747508537581871,13,[2,5,7,36787,22321487,313156289]),
  (36000345495017075163743,5,[2,18000172747508537581871]),
  (9013441,7,[2,2,2,2,2,2,3,5,41,229]),
  (371479679,7,[2,19,229,42689]),
  (5389427182933,2,[2,2,3,3,13,31,371479679]),
  (39753026000841430736202739,2,[2,3,17,71,113,9013441,5389427182933]),
  (6737347,2,[2,3,3,7,11,4861]),
  (17282641,7,[2,2,2,2,3,5,107,673]),
  (85699214027162273,3,[2,2,2,2,2,23,6737347,17282641]),
  (171398428054324547,2,[2,85699214027162273]),
  (39753026000841430736204399,11,[2,1637,70841,171398428054324547]),
  (183001813,13,[2,2,3,7,281,7753]),
  (1830018131,2,[2,5,183001813]),
  (4501844602261,6,[2,2,3,5,41,1830018131]),
  (15400819388024085523,2,[2,3,13,61,719,4501844602261]),
  (77371252474330921813868321,3,[2,2,2,2,2,5,17,1847,15400819388024085523]),
  (1879567,3,[2,3,13,24097]),
  (1033098528250897,5,[2,2,2,2,3,61,187721,1879567]),
  (9178084516527985980293,2,[2,2,7,97,3271,1033098528250897]),
  (77371252474330921813869991,3,[2,3,5,281,9178084516527985980293]),
  (875324147,2,[2,47,983,9473]),
  (59065122791267,2,[2,33739,875324147]),
  (3000018942319160744173,2,[2,2,3,3,17,149,557,59065122791267]),
  (36000227307829928930077,2,[2,2,3,3000018942319160744173]),
  (6085199,7,[2,7,97,4481]),
  (36000227307829928931757,5,[2,2,3,3,103,157,44053,230683,6085199]),
  (355229879,7,[2,379,468641]),
  (1066400096759,7,[2,19,79,355229879]),
  (3508456318337111,7,[2,5,7,47,1066400096759]),
  (4601311025550610228138711,6,[2,3,3,5,11,13,181,563,3508456318337111]),
  (10997221,10,[2,2,3,5,13,23,613]),
  (109972211,2,[2,5,10997221]),
  (726476425867,2,[2,3,3,367,109972211]),
  (4358858555203,2,[2,3,726476425867]),
  (4601311025550610228140401,6,[2,2,2,2,5,5,13,1021,198829,4358858555203]),
  (974043121,17,[2,2,2,2,3,5,61,66533]),
  (92503546417588590527,5,[2,11,23,223,841637,974043121]),
  (41352847,5,[2,3,41,97,1733]),
  (372822159893,3,[2,2,7,7,13,29,41,109,1129]),
  (92503546417588592227,2,[2,3,41352847,372822159893]),
  (8430769,11,[2,2,2,2,3,3,127,461]),
  (7153783033949,2,[2,2,37,107,1597,282869]),
  (708664733765282327176751,22,[2,5,5,5,47,8430769,7153783033949]),
  (14157709,2,[2,2,3,193,6113]),
  (56630837,2,[2,2,14157709]),
  (199073505353,3,[2,2,2,179,4253,32687]),
  (708664733765282327178461,2,[2,2,5,7,449,56630837,199073505353])
]

set_option maxHeartbeats 0 in
private def gaps_6 : List (ℕ × ℕ × List ℕ) := [
  (159,103742941305470707259,[1277,1307,1409,1481,1637,1667,1871,2207,2333,2347,2609,2693,2699,2861,3187,3191,3301,3407,3463,3779,3853,3989,4289,4327,4903,4993,5309,5839,6287,6679,6991,7937,8329,9769,10099,19333,21683,27271,28181,39733,45281,46957,49463,53861,54469,59069,63587,69257,71707,81611,124001,147881,148457,158759,160499,163181,166847,172217,347003,423389,452131,463787,627197,1079011,1212709,1596071,2513123,3477737,6312703,7407299,11144951,14629063,15282737,27286643,31880531,71951353,79372171,300683023,474395549]),
  (160,48186815362225632199,[1283,1289,1307,1399,1459,1489,1613,1669,1693,1723,1733,1913,2003,2237,2239,2269,2633,2749,3023,3067,3407,3499,3733,3739,4093,4219,4583,4933,4999,5101,5387,5419,5507,6323,7193,7727,8209,8707,9839,10079,10091,12113,12487,13781,17011,18719,18973,19973,20509,20899,22391,22541,23561,28439,40949,43933,56479,58477,62981,70997,72253,100361,132199,173267,185063,255371,318181,336989,383371,392519,542837,652189,750803,812633,877133,1268233,1389917,2110519,2553917,2730181,3715853,3730147,4091071,4222399,4398011,4963349,11126083,20124581,36500027,45729869,74496361,85685543,128521457]),
  (161,128155882324029126377,[1439,1459,1511,1811,1867,1871,1873,1979,2027,2063,2131,2381,2411,2609,2693,2857,2903,3023,3061,3457,3637,4091,4493,4663,4931,5023,5039,5443,5581,6271,6473,6619,7577,8821,10103,10979,13469,13873,15161,15349,15797,16631,20903,26417,28393,30649,32323,35081,37123,37337,39163,41213,64187,65123,66337,72109,73867,104183,104513,114757,118901,121351,123953,126107,137453,144779,166679,178361,183203,187907,239671,293149,326563,327889,361463,366193,370169,474499,530129,564163,744767,813931,856021,894211,1132639,1914769,2443789,2814233,14234641,15339361,17797099,41227237,173110277]),
  (162,37000050532982734598617,[1361,1427,1433,1481,1567,1669,1699,1709,1777,1931,2273,2293,2309,2389,2393,2423,2579,2903,2969,3019,3023,3083,3167,3169,3307,3407,3793,3989,4787,4967,5323,5333,5737,6637,6661,7331,7517,7691,9539,9749,9973,11311,11731,13259,18119,21559,24917,26003,28181,32749,36293,50291,59743,78919,84967,90239,90397,92033,93281,93523,122263,167261,192043,222877,253751,275573,285283,322999,382069,433813,458987,472709,507401,520213,596669,613507,652087,721481,790333,868741,1034167,1088611,2482097,2498893,2703941,3895117,4317667,5260243,5703713,6417457,9960157,11028601,11206759,16488341,19988671,23146931,30203881,30372113,36481561,71030581,92356001,116679293]),
  (163,87953146031629255873,[1279,1283,1319,1367,1427,1481,1549,1571,1621,1663,1667,1721,1747,1777,1783,1811,1907,2111,2153,2179,2237,2333,2557,3191,3463,3547,3727,4157,4177,4423,4651,5323,5347,5639,5839,7507,8297,8627,8839,9629,9901,9949,10273,10771,11399,13339,13397,17489,17921,21751,22279,25577,30029,30817,35533,36809,55469,73907,90697,107209,115117,137737,142271,223337,256889,356219,371131,398473,582319,667649,1506091,1538851,1697389,1790059,1843511,2161141,2545343,3042059,3730033,6170713,8712713,9738359,11630867,12961717,18128329,20548141,21308543,21603431,27982849,43589963,45861929,60755743,3572927363]),
  (164,37700314385489916706517,[1429,1553,1559,1571,1747,1931,2141,2221,2339,2411,2441,2753,3347,4337,4483,4919,4951,5081,5197,5683,6263,6521,7331,7703,8009,8537,8893,9029,9349,10139,10529,10663,10993,11897,12853,13807,13883,14561,15139,15227,15331,16519,16993,19531,21739,22943,25841,26293,28211,29599,33199,33353,35573,40093,40471,45763,49669,53639,59243,67103,70141,71909,72109,74699,84631,87517,94951,105277,137369,161093,163993,172681,206299,218083,251263,285199,294241,310883,321617,379459,424003,450949,516811,845459,1150783,1287467,1293961,1391029,1426543,1572419,1673681,1833677,2141617,3018329,5666621,6826007,10194337,29942531,1404933931]),
  (165,36000345495017075162093,[1427,1447,1481,1489,1493,1511,1567,1571,1619,1663,1669,1699,1831,2029,2161,2371,2549,2617,2663,2699,3373,3499,3709,4099,4861,4933,4957,5479,5801,6353,7109,7307,7643,7933,8161,9907,10861,11117,11969,14461,15401,17167,17449,19379,20407,20441,24407,26737,31039,31123,33601,33797,37309,41047,42461,44773,44797,46171,66509,78203,80933,95393,132157,156799,208387,285287,288413,310693,358691,376199,474769,479593,604603,675643,897053,952957,1205173,1321633,1964033,2075779,2458843,2661413,3576829,4283701,4305583,5262757,10407511,11349259,11671987,12477919,14613323,16583747,27500647,27912707,39355717,53393399,987259463]),
  (166,39753026000841430736202739,[1511,1553,1693,1741,1777,1787,2011,2141,2551,2659,2851,3041,3331,3557,3559,3881,4127,4153,4211,4253,4517,5051,5261,5309,5563,5881,6287,6547,6863,7027,8269,8783,9007,9491,9931,10651,10957,14759,15767,17093,17669,18413,18749,18899,20183,21059,21997,22093,27397,34351,34651,35771,36151,38167,61121,62129,71837,73483,73709,89273,89521,93761,104681,168331,170371,177979,198851,199657,203011,210097,217457,219409,220279,244669,325513,351061,436831,447427,683323,926111,937841,1717043,2365607,3525167,4891457,6123629,10309919,12171539,14784233,26763749,30858241,50536841]),
  (167,77371252474330921813868321,[1471,1481,1567,1667,1741,1787,1877,1973,1997,2113,2179,2311,2579,2861,3023,3037,3359,3659,4229,4357,4423,5147,5279,5419,5639,5903,6091,6277,6551,6991,7433,7703,7717,7933,8059,8269,9859,10487,10499,12289,12619,12757,13691,16433,18287,19433,24659,29633,36847,38903,40627,41687,43003,50767,55633,57373,60763,71843,72763,87833,91297,99191,143729,146603,154613,159311,193147,241651,320153,381019,438479,471509,521809,565463,776627,837923,873043,906331,1083983,1179499,1678381,2131573,3063443,3965723,4454407,15792613,17974373,18322663,18344873,29680139,39175613,48136511,49585847,52381799]),
  (168,36000227307829928930077,[1319,1409,1579,1831,2081,2309,2549,2557,2689,2843,2971,3163,3319,3371,3701,3719,3767,4093,4517,4637,4723,4813,5741,6073,6521,8011,8693,9733,9883,10781,10799,12113,13627,13721,19531,22907,24469,27653,30677,31391,32159,35083,41983,43577,50789,52379,61547,68791,72019,78941,83459,93407,132257,136691,142049,145423,156641,162359,166703,177811,189407,220757,374159,389773,397303,533777,605413,613807,632747,1350367,2050459,2091389,2197781,20212531,21454441,21887807,61436161,69933499,85760287,120490141,124574269,143716897]),
  (169,4601311025550610228138711,[1279,1301,1327,1367,1627,1753,1759,1889,1913,1987,2081,2447,2683,2789,2797,3637,5147,5471,5813,6067,6761,6833,7523,7649,7919,8069,8089,10141,11579,11969,12263,12497,17851,18539,18773,19891,21839,24611,29333,31607,31817,32381,34213,36313,37123,37549,47303,49277,54251,54499,63199,64019,85381,87257,127549,232669,251467,341839,485081,505321,587599,658649,676649,682009,754981,759961,849127,882779,1030049,1284293,1762933,1853263,2319901,2558333,2722477,2984609,3099409,4879547,7323577,8419783,8478653,14518123,18622817,19066577,25160857,26080777,37243769,41957197,57190841,86132593,160203881]),
  (170,92503546417588590527,[1303,1493,1597,1783,1811,1879,2243,2267,2657,3253,3527,3673,3917,4019,4133,4363,4441,4457,4561,4603,4993,5569,7717,8191,8231,8423,8543,10501,12241,12329,15803,16987,17053,20921,25763,26693,26731,29629,29717,34313,37423,54419,57329,71809,74527,77141,81559,87613,88411,96749,99241,106207,128599,161141,164743,205097,242279,283207,380207,382427,394223,654613,934981,1058549,1104767,1180891,1320541,1385861,1842289,2487431,2765093,3925037,4341593,4485953,5711527,9139751,9144493,16134947,16480283,31561811,31931177,76339463,89208799,164257001]),
  (171,708664733765282327176751,[1373,1409,1637,1663,1847,2113,2297,2309,2417,2447,2551,2609,2801,2887,3109,3257,3593,3863,3911,5501,5927,6287,6691,7753,8389,8431,8573,8599,9013,9871,10657,10709,12073,13397,15091,15277,15451,17021,20327,24439,27011,29399,33529,36473,36643,36761,37853,41579,43969,44851,47599,48563,67601,93887,122131,125269,135533,138629,176207,221021,286043,316259,320539,326141,776693,947351,1554521,1820129,1846171,2479027,3152627,3863309,4618333,4746667,4847153,12854747,15497291,25981909,516831923])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_6_ok : checkChunk 159 171 certs_6 gaps_6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_7 : List (ℕ × ℕ × List ℕ) := [
  (1800001220666271129007,3,[2,3,43,71,971,1811,150089,372313]),
  (77371252469118998209236889,7,[2,2,2,3,3,3,199,1800001220666271129007]),
  (130746221,3,[2,2,5,11,19,31,1009]),
  (208049657,3,[2,2,2,1193,21799]),
  (4515483267893968703,5,[2,83,130746221,208049657]),
  (9030966535787937407,5,[2,4515483267893968703]),
  (690814754188562484011059,3,[2,3,11,19,61,9030966535787937407]),
  (77371252469118998209238609,3,[2,2,2,2,7,690814754188562484011059]),
  (6830398939865723,2,[2,13,419,1499,3319,126023]),
  (77371252463983183081811801,3,[2,2,2,5,5,149,380117,6830398939865723]),
  (363971591,7,[2,5,37,59,16673]),
  (13927643,2,[2,61,114161]),
  (21504280793,3,[2,2,2,193,13927643]),
  (393657364196659,2,[2,3,3,3,3,113,21504280793]),
  (286560194311048826228939,2,[2,363971591,393657364196659]),
  (77371252463983183081813531,2,[2,3,3,3,5,286560194311048826228939]),
  (6058649,3,[2,2,2,757331]),
  (178081212378533753,3,[2,2,2,6353,578327,6058649]),
  (130711609885843774703,5,[2,367,178081212378533753]),
  (1338296467,2,[2,3,13,13,29,71,641]),
  (31264451,2,[2,5,5,7,7,7,1823]),
  (48835072463,5,[2,11,71,31264451]),
  (130711609885843776443,2,[2,1338296467,48835072463]),
  (958843657,5,[2,2,2,3,3,3,3,17,87041]),
  (36207649,17,[2,2,2,2,2,3,3,3,3,61,229]),
  (29328195691,2,[2,3,3,3,3,5,36207649]),
  (41294099532929,6,[2,2,2,2,2,2,2,11,29328195691]),
  (475135024904107611376237,2,[2,2,3,958843657,41294099532929]),
  (26865269,2,[2,2,2141,3137]),
  (53730539,2,[2,26865269]),
  (18948569,3,[2,2,2,83,28537]),
  (260085973751411,2,[2,5,37,37097,18948569]),
  (475135024904107611377987,2,[2,17,53730539,260085973751411]),
  (20023011373,6,[2,2,3,7,13,29,67,9437]),
  (80092045493,2,[2,2,20023011373]),
  (5559600437353,5,[2,2,2,3,3,13,13,31,71,207589]),
  (169206313037524085550011021,2,[2,2,5,19,80092045493,5559600437353]),
  (6445853,3,[2,2,7,7,32887]),
  (1686563,2,[2,281,3001]),
  (31163680339439,7,[2,79,83,1409,1686563]),
  (169206313037524085550012781,10,[2,2,3,5,101,139,6445853,31163680339439]),
  (26080213,2,[2,2,3,109,127,157]),
  (86454343,5,[2,3,3,13,53,6971]),
  (238269281,3,[2,2,2,2,2,5,17,251,349]),
  (10007309803,2,[2,3,7,238269281]),
  (40029239213,2,[2,2,10007309803]),
  (80058478427,2,[2,40029239213]),
  (361023337029651191344064387,2,[2,26080213,86454343,80058478427]),
  (869289221,2,[2,2,5,17,421,6073]),
  (1348404723466267,2,[2,3,7549,36809,808771]),
  (361023337029651191344066157,2,[2,2,7,11,869289221,1348404723466267]),
  (32031761,3,[2,2,2,2,5,367,1091]),
  (1212342669524489039,11,[2,41,467,988357,32031761]),
  (4591958808448499496305287,3,[2,3,11,57389,1212342669524489039]),
  (2487021973,5,[2,2,3,61,107,113,281]),
  (1758629,2,[2,2,139,3163]),
  (21103549,2,[2,2,3,1758629]),
  (8188177013,2,[2,2,97,21103549]),
  (40138443717727,5,[2,3,19,43,8188177013]),
  (4591958808448499496307067,2,[2,23,2487021973,40138443717727]),
  (23103452447,5,[2,29,29,47,292249]),
  (199890572137560908423,5,[2,7,13,383,124121,23103452447]),
  (1201043,2,[2,67,8963]),
  (2402087,5,[2,1201043]),
  (3589189,2,[2,2,3,299099]),
  (9949231909,2,[2,2,3,3,7,11,3589189]),
  (199890572137560910213,2,[2,2,3,17,41,2402087,9949231909]),
  (2957547413,2,[2,2,821,900593]),
  (11390978659,2,[2,3,23371,81233]),
  (45563914637,2,[2,2,11390978659]),
  (77371252462661037114474313,5,[2,2,2,3,47,509,2957547413,45563914637]),
  (1023133,2,[2,2,3,11,23,337]),
  (1526431,6,[2,3,5,17,41,73]),
  (207625144621,2,[2,2,3,5,2267,1526431]),
  (77371252462661037114476113,5,[2,2,2,2,3,13,71,8221,1023133,207625144621]),
  (1829459,2,[2,349,2621]),
  (57450082193833727,10,[2,17,313,601,13679,656657]),
  (1034101479489007087,3,[2,3,3,57450082193833727]),
  (10341014794890070871,26,[2,5,1034101479489007087]),
  (227021551027737529987065469,6,[2,2,3,1829459,10341014794890070871]),
  (5050849,13,[2,2,2,2,2,3,11,4783]),
  (49292501,2,[2,2,5,5,5,5,19717]),
  (112658961108924189199,3,[2,3,3,23,1093,5050849,49292501]),
  (227021551027737529987067279,7,[2,23,71,617,112658961108924189199]),
  (7593529,7,[2,2,2,3,41,7717]),
  (2682331,3,[2,3,5,7,53,241]),
  (600627557521,17,[2,2,2,2,3,3,5,311,2682331]),
  (604462916099961329403989,2,[2,2,17,1949,7593529,600627557521]),
  (4401799,3,[2,3,367,1999]),
  (8521318009,22,[2,2,2,3,3,7,29,583013]),
  (604462916099961329405809,7,[2,2,2,2,3,11,23,1327,4401799,8521318009]),
  (404367281,3,[2,2,2,2,5,863,5857]),
  (4301894477035543,3,[2,3,73,107,227,404367281]),
  (6166696902518818321813,2,[2,2,3,3,3,13,1021,4301894477035543]),
  (37000181415112909930879,6,[2,3,6166696902518818321813]),
  (1605767,5,[2,19,42257]),
  (176634371,2,[2,5,11,1605767]),
  (353268743,5,[2,176634371]),
  (706537487,5,[2,353268743]),
  (10618797767168477,2,[2,2,103,36479,706537487]),
  (37000181415112909932709,2,[2,2,3,3,3,7,11,419,10618797767168477])
]

set_option maxHeartbeats 0 in
private def gaps_7 : List (ℕ × ℕ × List ℕ) := [
  (172,77371252469118998209236889,[1327,1483,1511,1531,1663,1789,1867,1997,2113,2129,2213,2237,2531,2551,2557,2663,2707,2719,2729,2741,3361,3461,3469,3739,4801,5153,5581,6029,6959,6983,8219,8317,8941,9413,9623,9901,11941,12071,12301,13267,14149,14411,14563,15383,16007,19333,19507,27109,31081,39089,41597,43397,44851,49451,55163,71549,88523,101449,113371,116141,128599,154373,201787,217489,228983,388313,513509,575591,607261,910229,951787,1009651,1104959,1299791,1416851,1532287,1675133,2337949,2447479,2619229,2731693,4234019,5408719,6887821,7898291,8149789,12839753,19199533,39206407,50529293,89878001,90736661]),
  (173,77371252463983183081811801,[1423,1511,1579,1627,1637,1721,1759,1979,2017,2273,2333,2531,2551,2579,2687,3109,3167,3209,3449,3613,3617,4957,5153,5197,6007,6151,6247,6709,7459,7549,9161,9623,9643,9719,10399,11047,11497,14407,18131,22381,24223,28817,29297,33413,34217,34513,35447,47059,47353,49139,53849,55487,71777,71983,79309,86389,87251,94847,99391,111491,116993,124781,130619,135119,155693,188941,211543,211859,243809,277429,279847,302909,303049,336397,442843,451987,469753,566759,779993,998429,1139539,1160167,1742527,2176997,2804509,4417397,6235909,7039001,7737487,13978313,24429733,27760631,47868649,105875719,384493951]),
  (174,130711609885843774703,[1319,1489,1601,1657,1831,1877,2099,2239,2411,2551,2633,2663,2731,2791,2851,2857,2971,3251,3313,3467,3733,4211,4363,4397,4421,4583,4931,5087,5309,5483,5527,6007,6469,7919,8831,9199,9337,11131,12241,12301,12487,14323,14723,15349,17509,17659,17683,18133,18253,18341,31741,32381,34141,37967,41051,45293,45673,53197,78593,90907,108401,118633,127363,150131,152147,152423,158747,212999,228539,268721,277003,293149,294829,319027,375779,381911,467213,530897,618971,645647,712711,826363,955919,1064813,1312523,1619677,1666351,2904571,2920013,2985991,3088081,5360977,5392577,6093287,6164537,7573939,10885373,12789037,16682959,23926561,30439447,37406417,44364121,77909437,121965971,1283042359]),
  (175,475135024904107611376237,[1321,1583,1601,1663,1697,1747,1783,1931,2063,2333,2579,2591,2593,2683,2707,2741,2749,2887,3019,3049,3229,3301,3407,3673,3719,5003,5273,5281,5477,5743,7019,7151,7331,7489,7949,8161,8233,9377,10223,10889,11059,11503,12967,13337,15497,15797,21871,23747,23873,26053,28319,31193,37117,37363,39409,45779,49297,50077,51539,57367,63467,73721,74891,80039,125221,126019,149027,180179,216071,249229,307903,508903,545939,551297,818561,1145831,1712149,1912499,1971479,3975463,4003861,4125553,4266629,5512537,6327359,8065133,11559901,19285397,25318591,34405307,38884133,46513693,114430123,278060989,1266080507]),
  (176,169206313037524085550011021,[1277,1487,1831,1873,1987,2069,2269,2371,2477,3041,3767,3803,3851,4243,4547,4673,4793,4831,4877,4909,6263,6659,7517,7583,7789,8423,8563,8803,11827,13577,13763,19433,20483,22621,23417,27031,32063,42793,46751,47287,54583,56773,63389,63689,77171,80317,87977,89501,92467,101477,101869,102437,113041,122663,187009,209189,219217,251143,252761,289019,300869,324301,357653,375457,382427,401407,533971,663881,742307,833201,1223119,1291799,1451243,1472959,1755877,1788613,1982639,2021651,2335187,2943137,3107249,3160919,3644129,5134331,5175343,6449431,7369477,11935951,14431567,14670731,14956507,15755171,18697639,21812737,25959911,32265599,49927373,52924373,130284239]),
  (177,361023337029651191344064387,[1297,1361,1373,1399,1433,1481,1571,1597,1607,1609,1657,1801,1867,1993,2089,2099,2221,2309,2341,2377,2549,3221,3359,3527,3911,3919,4673,4831,5471,6637,7393,7643,8747,9719,9767,9901,10007,10321,12973,13249,14551,15377,17183,20507,20903,21851,23909,25741,25841,27583,30431,34919,41221,46817,64591,72091,75511,76159,86137,116341,134807,137437,144773,149057,158341,195341,282677,309707,428683,449411,550441,654727,1328101,1917563,2275103,3794753,4178399,4442953,5735857,6522931,6664831,7248377,8053921,9253243,12293173,13316783,13457137,14979791,20572729,26392679,26912629,33918589,53283193,71714413,86627771,193388551]),
  (178,4591958808448499496305287,[1277,1291,1321,1361,1409,1423,1471,1483,1663,1789,1993,2063,2237,2447,2531,2819,2957,3001,3037,3119,3191,3853,4931,4933,5227,5639,5647,6359,6577,6959,7369,7933,11257,11491,14779,15137,15439,15881,17881,19489,21701,23371,23887,31771,34301,39043,41611,44059,45767,47407,49409,51421,61027,66821,69827,75017,81953,95483,97169,111467,119069,149297,163697,176419,178793,179099,188281,216233,247451,269429,423083,449663,537611,539881,566701,1430887,1508417,2296117,2464831,2983021,3428497,3442409,4895591,6017629,12830029,13062949,17229301,21931199,23360087,26335937,29462987]),
  (179,199890572137560908423,[1259,1279,1291,1303,1381,1409,1423,1499,1559,1567,1663,1811,1907,2207,2251,2333,2381,2399,2671,2909,3041,3307,3361,3659,3779,4021,4657,4987,5101,5527,5647,5683,7321,7349,7621,8179,10799,11383,15373,15551,20333,22157,23549,25073,25301,26861,34721,40099,44777,50767,53987,54497,59999,63331,63667,64679,76259,76949,77687,78229,104551,106363,108821,112643,115363,126223,128413,155773,179579,190543,193841,195077,202777,205783,227089,269923,270659,309007,310117,317777,408431,478573,671269,1035043,1752643,4470413,4937791,7028137,7866091,8437901,16574893,19368787,26861053,34761457,50734973,51583019,98021747]),
  (180,77371252462661037114474313,[1291,1423,1471,1693,1733,1777,1801,1901,1951,1973,1987,1993,2069,2131,2137,2221,2707,2713,2753,3221,3449,3541,3547,3571,3701,3931,4051,4139,4409,4787,4793,4871,5023,5059,5227,6047,6053,6151,6163,6221,7307,8923,12251,12527,13877,14843,16091,19121,21577,21977,21997,22349,24121,25679,27437,43793,45077,45553,70841,73351,84127,84199,92143,95441,110581,143699,144931,163613,164911,172127,186119,206639,207671,301141,319321,388099,499957,701669,713407,756629,859561,955277,1192141,1225129,1256891,1361431,1812439,2573003,4128119,4600061,5829911,10149257,12970987,14134291,15701971,16680793,22146491,23192473,26866199,46179647,53966197,67518233,81253247,114016157,677405143]),
  (181,227021551027737529987065469,[1439,1571,1619,1709,1877,1879,1933,1979,2003,2269,2273,2393,2767,2887,3449,3529,4007,4271,4391,4507,5107,5179,6379,6661,6823,7043,7411,7537,7907,8737,9491,9721,10111,10301,12253,12511,13633,14767,15199,15809,15889,16339,20707,21737,22993,25793,27031,27583,28283,31013,33311,34841,35089,39703,40277,42157,45131,47681,49103,49253,53609,58061,63247,66271,70979,80911,91291,95311,102203,114913,115657,117959,118669,133669,135671,160711,169319,192557,218941,234161,297719,314401,343219,353053,365251,380843,446333,491489,495983,507029,523219,864151,982273,1215779,1347019,1393957,1514423,2120753,2285677,3463099,3936103,8783609,11190077,13819121,14586469,16840573,29299939,42663311,43615777,46136729,68942767]),
  (182,604462916099961329403989,[1307,1399,1627,1709,1733,1741,1777,1847,1879,1979,2003,2017,2063,2113,2137,2333,2341,2347,2621,2719,2917,3137,3163,3251,3469,3533,3677,4523,4637,4871,4987,5717,6521,6551,6907,7283,7727,8243,10303,10499,10597,10639,10867,11093,11483,12527,12589,13537,14779,17351,17839,18253,19489,19963,21787,33289,33403,43063,44269,44449,45127,45827,46499,52051,56807,57047,59611,65371,66377,71023,157999,217691,298159,320839,350711,487741,525529,527599,586349,691931,711583,750151,1117177,1157159,1549081,1831747,2485187,3448681,4934651,5153437,5676467,7729487,13779793,18842491,20468011,31678039,81523873,478014683]),
  (183,37000181415112909930879,[1259,1279,1301,1307,1327,1423,1451,1543,1609,1657,2011,2029,2153,2371,2531,2803,3187,3323,4019,4783,5233,5261,5279,5387,5519,5639,7309,7687,7853,9011,9241,11699,12157,12239,13187,13297,14629,15083,16987,17551,18251,19553,21323,23561,23767,25673,27271,28817,28837,31069,31139,31567,32941,38167,41179,42409,42853,45377,45779,50119,56479,63389,71971,74311,77359,77719,87103,89891,90901,90947,97397,98473,123269,124459,127781,139591,151967,154157,172423,176459,194899,203909,206639,248509,314263,346627,375059,434719,789847,818723,832063,945949,1602529,1960771,2402039,2795887,3482147,3597197,4253567,5665903,6041303,6066383,6870377,8537983,9298747,9583081,52323527])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_7_ok : checkChunk 172 183 certs_7 gaps_7 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_8 : List (ℕ × ℕ × List ℕ) := [
  (30632143,3,[2,3,19,167,1609]),
  (122528573,2,[2,2,30632143]),
  (5745648001,13,[2,2,2,2,2,2,2,3,5,5,5,119701]),
  (229825920041,3,[2,2,2,5,5745648001]),
  (1028581000060354781113319,7,[2,7,2609,122528573,229825920041]),
  (512233338030056680994432863,3,[2,3,83,1028581000060354781113319]),
  (65957867,2,[2,13,97,26153]),
  (138221569916669,2,[2,2,7,74843,65957867]),
  (133943335884608261113,5,[2,2,2,3,3,43,313,138221569916669]),
  (512233338030056680994434703,5,[2,7,7,39023,133943335884608261113]),
  (18381967,3,[2,3,311,9851]),
  (73527869,2,[2,2,18381967]),
  (100680516487940227,5,[2,3,19,2909,4129,73527869]),
  (622337118707239085237867807,5,[2,13,971,244843,100680516487940227]),
  (3762163,2,[2,3,3,47,4447]),
  (2678660057,3,[2,2,2,89,3762163]),
  (1548265512947,2,[2,17,17,2678660057]),
  (138656466277481533,5,[2,2,3,17,439,1548265512947]),
  (622337118707239085237869657,13,[2,2,2,3,3,7,17,19,79,349,138656466277481533]),
  (123988171,12,[2,3,5,23,179693]),
  (15622509547,2,[2,3,3,7,123988171]),
  (31237957719684757,2,[2,2,3,3,67,829,15622509547]),
  (172233338035661427996026473,5,[2,2,2,3,7,557,58921,31237957719684757]),
  (38625247,5,[2,3,3,11,195077]),
  (3637087,3,[2,3,606181]),
  (1398017,3,[2,2,2,2,2,2,2,2,43,127]),
  (19572239,7,[2,7,1398017]),
  (123863528688359821,2,[2,2,3,5,29,3637087,19572239]),
  (172233338035661427996028333,2,[2,2,3,3,38625247,123863528688359821]),
  (44837197,2,[2,2,3,61,61253]),
  (9415811371,10,[2,3,5,7,44837197]),
  (198673619928101,7,[2,2,5,5,211,9415811371]),
  (86899046662071664997,2,[2,2,43,2543,198673619928101]),
  (531506722032495269637700891,10,[2,3,5,13,15683,86899046662071664997]),
  (9996902012084543,5,[2,29,131,457,7561,380777]),
  (531506722032495269637702761,3,[2,2,2,5,2311,575153,9996902012084543]),
  (103029666671,7,[2,5,7,179,1093,7523]),
  (3129383,5,[2,337,4643]),
  (465838056973903,3,[2,3,67,353,1049,3129383]),
  (79000000000003679377069858799,17,[2,823,103029666671,465838056973903]),
  (7477377643,5,[2,3,3,7,101,367,1601]),
  (2572460009113,13,[2,2,2,3,7,53,113,311,8221]),
  (79000000000003679377069860679,3,[2,3,3,401,569,7477377643,2572460009113]),
  (4509623,5,[2,13,107,1621]),
  (9019247,5,[2,4509623]),
  (718607537,3,[2,2,2,2,4073,11027]),
  (6182899248349,2,[2,2,3,3,239,718607537]),
  (3733289118707267491829280101,2,[2,2,5,5,43,15569,9019247,6182899248349]),
  (3547571,6,[2,5,13,29,941]),
  (4834421,13,[2,2,5,37,47,139]),
  (9655421,2,[2,2,5,19,25409]),
  (1026924141017303,5,[2,11,4834421,9655421]),
  (33938991988247886289357109,2,[2,2,17,137,3547571,1026924141017303]),
  (3733289118707267491829281991,11,[2,5,11,33938991988247886289357109]),
  (14826733,2,[2,2,3,227,5443]),
  (32519167,5,[2,3,433,12517]),
  (203487711927491,6,[2,5,97,6451,32519167]),
  (4883778117028144439778057967,5,[2,3,3,7,29,443,14826733,203487711927491]),
  (2585179,2,[2,3,3,19,7559]),
  (6032491,2,[2,3,5,211,953]),
  (2657783467350413672957,2,[2,2,7,19,563,569,2585179,6032491]),
  (4883778117028144439778059867,2,[2,41,22409,2657783467350413672957]),
  (602926400311,3,[2,3,5,13,137,1259,8963]),
  (8101238311029153282478027583,5,[2,17,1873,309713,681257,602926400311]),
  (11169541,2,[2,2,3,3,5,62053]),
  (130705277,2,[2,2,13,13,239,809]),
  (35038030808828569,13,[2,2,2,3,11169541,130705277]),
  (8101238311029153282478029493,2,[2,2,3,13,367,457,8837,35038030808828569]),
  (7215821,2,[2,2,5,17,19,1117]),
  (1269984497,3,[2,2,2,2,11,7215821]),
  (18440174896441,23,[2,2,2,3,5,11,11,1269984497]),
  (2844230000030892453360363713,3,[2,2,2,2,2,2,1787,12697,106217,18440174896441]),
  (1347569,3,[2,2,2,2,84223]),
  (3042901,10,[2,2,3,3,3,5,5,7,7,23]),
  (5573553290419781,2,[2,2,5,41,1459,1531,3042901]),
  (2844230000030892453360365633,3,[2,2,2,2,2,2,61,97,1347569,5573553290419781]),
  (3622453,2,[2,2,3,83,3637]),
  (17830723,5,[2,3,7,13,17,17,113]),
  (862900008863,5,[2,24197,17830723]),
  (6251629451611601879,17,[2,3622453,862900008863]),
  (150039106838678445097,7,[2,2,2,3,6251629451611601879]),
  (79000000000070617457785681219,2,[2,3,3,29,389,2593,150039106838678445097]),
  (203693417,3,[2,2,2,53,480409]),
  (428116081,11,[2,2,2,2,3,5,7,254831]),
  (6958978091421767,5,[2,83,181,541,428116081]),
  (79000000000070617457785683149,2,[2,2,13933,203693417,6958978091421767])
]

set_option maxHeartbeats 0 in
private def gaps_8 : List (ℕ × ℕ × List ℕ) := [
  (184,512233338030056680994432863,[1319,1487,1499,1553,1831,1867,1933,1973,1987,2131,2153,2333,2521,2591,2699,2789,3167,3259,3331,3413,3491,3583,3617,4219,4481,4519,4943,5059,5237,5657,7949,8329,9803,11027,11119,12659,12757,12907,13721,16103,18169,19183,23189,30557,32309,32369,33053,34961,38153,44279,47389,50231,53269,56167,56359,63841,83089,85513,92179,111109,113149,124139,130027,155087,180503,213791,221831,227497,230863,257561,278491,295751,365333,387577,812443,1197649,1258141,1265081,1322171,1462861,2364833,2665007,3116549,5975257,6283447,6893933,7057139,7098677,8255903,8373487,8796961,11052347,11584169,21448457,42903899,82213213,439766429,467228261]),
  (185,622337118707239085237867807,[1283,1291,1453,1489,1511,1571,1579,1583,1613,1669,1693,1699,1733,1747,1777,1823,2069,2089,2273,2459,2689,2713,3049,3119,3253,3593,4283,4523,4919,4999,5021,5107,5431,5689,6857,7109,7411,8329,9511,11593,11681,11987,12119,13337,13513,19717,20479,21011,21143,23447,25801,30319,35401,36229,37313,45989,50417,51797,55663,61261,72103,92489,99017,109597,116009,120607,136217,159869,174467,228853,257399,267049,292601,381481,386611,470021,521357,532687,699791,766049,964283,1053971,1180847,1824269,3604907,3746983,4165361,4373443,5348423,5394569,5671403,6833107,6946273,7749493,8590889,10461263,14246359,15744899,18694703,96414397]),
  (186,172233338035661427996026473,[1283,1297,1319,1367,1459,1583,1621,1669,1871,2411,2927,3037,3307,3457,3769,3907,4129,4639,4721,4919,5309,5351,5867,6113,6121,7127,7547,7703,7993,9397,12541,12757,12911,14387,14503,16073,16339,17191,19463,20807,21787,22639,22853,26863,28837,30313,35327,37441,41011,51683,52379,53479,69337,71479,77347,87911,100801,112087,121559,133183,147629,149399,169591,205463,253081,270791,271499,297779,298213,304417,313909,367453,377737,387749,434989,435619,692149,732287,858997,1064411,1140281,1318073,1399319,1486117,1598581,2003999,3081643,4238833,4889377,6449071,8019397,9909499,10294783,12909427,18915439,20159443,26210479,29118367,33525299,33808891,36985441,77390741,94536217,132181213,166476493]),
  (187,531506722032495269637700891,[1453,1489,1637,1669,1787,1811,1823,1907,2293,2521,2683,2917,3011,3061,3469,3631,3823,4157,4289,4591,4751,4889,5119,5197,5399,5441,6053,6287,6701,7127,8039,8431,8707,18899,19213,20393,21841,23087,32117,35537,41467,45181,45317,48847,54269,56359,60317,70003,75167,79367,82207,89273,89753,101363,101917,105907,108139,141829,145259,145501,161773,167759,179173,179953,207301,229181,235997,246971,258607,284573,417617,516277,594359,598399,624451,699437,717089,869369,933649,1032151,2130269,3487871,3722893,4212287,8898151,10434133,12497627,19878587,20497069,418510349]),
  (188,79000000000003679377069858799,[1283,1291,1301,1439,1483,1559,1753,1801,2371,2389,2503,2753,2927,3557,3671,3691,4397,5189,5233,5591,6037,6379,6421,6703,7219,7333,8681,9067,9221,9283,10501,11867,12823,13337,13831,14207,14657,14699,14951,16529,18311,20269,22447,25073,26423,28109,31393,37159,38053,40169,42499,44617,51797,53549,58679,64303,65837,71413,72883,80611,84787,100999,112069,121727,132199,135283,142979,178037,179989,182779,185021,277961,278111,370571,371383,375511,410143,444671,472457,482873,557377,599941,653243,880349,1181209,1188149,1193909,1281781,2020313,2457317,2809241,3169739,4717997,6543989,8080417,15575821,16982633,17436233,20272741,38748317,44308633,48751763,69746309,223062187]),
  (189,3733289118707267491829280101,[1277,1291,1327,1409,1439,1447,1483,1531,1543,1571,1697,1901,2053,2239,2273,2351,2473,2503,2591,2617,2621,2659,2729,2903,3023,3187,3361,3613,3691,3697,3907,4219,4243,4447,4493,4519,4583,4703,4759,5119,6043,6199,6733,7127,7177,7591,7687,8713,9221,9907,10867,10939,12889,13003,13931,14423,15233,17497,19819,21929,24107,24223,27259,29567,38693,43207,58453,61927,64007,66701,67189,72161,84481,87887,91957,132199,140527,145933,157103,182111,194521,210659,223129,225307,276763,348949,440371,464143,502487,536311,591653,634709,682637,697993,914041,1274929,1513417,1563157,1675799,3612607,5002321,6372521,6625459,7257851,8790841,13236637,19335923,20785207,20842889,27761021,146343317,202812163]),
  (190,4883778117028144439778057967,[1307,1409,1543,1553,1609,1759,1811,1823,2203,2221,2239,2381,2551,2617,2803,2957,3067,3229,3499,3617,3943,4483,4951,8243,8641,11159,11161,12071,12203,12227,14011,15287,17167,20261,20983,21143,21397,23447,24967,25169,25801,26261,26501,27779,27791,28591,34019,35323,35617,42089,42787,50359,50923,56479,58369,62057,62273,72973,77047,93377,94307,110083,113081,115183,121889,129763,145283,173779,190507,244567,290627,302903,314953,473659,512311,650059,677563,701837,758929,1075231,1296613,1319281,1368793,1569793,1621391,1786679,1799887,1924003,2261803,2304217,6009439,6028157,6461017,6759509,14965289,15070229,15615907,22791163,25108373,30315457,39329429,70211077]),
  (191,8101238311029153282478027583,[1327,1367,1409,1453,1483,1567,1669,1801,1847,1871,1997,2113,2213,2221,2311,2357,2383,2647,2659,2693,2729,2879,2917,3011,3331,3359,3463,3469,3779,3847,4091,4337,4451,4591,4663,4799,4967,5477,5693,6133,6163,7001,7349,8597,9001,9511,10631,11701,11777,12413,12619,13099,14683,14771,15349,15739,16421,18169,19553,21601,21661,22277,22993,25609,26393,27539,32993,42571,50441,54517,68879,75557,108413,114161,119227,132607,134951,156691,171047,204251,226753,264113,337871,443167,444877,571049,703907,765931,885301,1244261,1362017,1454003,1490243,1502161,1536077,1732051,1735463,1780613,2006959,2682853,2755301,4403803,4939769,5023331,6825323,10957451,13076923,13868189,17667379,18205001,44566013,990899443]),
  (192,2844230000030892453360363713,[1619,1667,1699,1913,1993,2083,2143,2153,2297,2339,2467,2659,2693,2707,2729,2777,2861,2917,2957,3253,3329,3793,3851,4357,4801,4973,5051,5099,5107,5419,6143,6263,7243,9439,9479,10301,10987,12113,12143,16319,17207,18059,18253,18457,20663,21839,22367,24683,27427,30161,35023,42701,46643,53077,53437,54251,63901,65701,67577,70009,71711,92987,120577,138571,147997,159059,168523,178933,204719,211657,238883,274837,277547,286609,289577,403969,559901,595577,649039,982171,1120501,2146813,2296001,2385139,3279973,5169817,5479823,5498473,5982037,6836587,8351719,9701719,10377583,11315987,11416637,13730881,14703223,15513209,20300719,38505161,79689067,114482257]),
  (193,79000000000070617457785681219,[1291,1301,1433,1493,1567,1709,1741,1801,1873,2011,2063,2131,2633,2953,3191,3229,3251,3319,3343,3469,4547,4783,5003,5639,5927,6329,6373,6619,6841,6967,7253,7297,7603,7993,8167,9127,9283,9521,9791,9859,11903,12041,12251,15289,17333,17669,19289,20929,21031,21059,22271,23251,23957,27271,27527,29429,32183,33577,40801,45197,53411,54193,54419,56671,81373,83339,85447,162709,164209,175691,225503,249499,268003,399647,433061,551099,626341,754907,775309,782011,790607,875477,879817,893339,908821,920393,950231,1322611,1403879,1987819,2904311,4288517,6083053,6594451,7098293,8947487,9223003,10018907,12275177,17905729,36242347,45681113,47186521,97668061,167407003])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_8_ok : checkChunk 184 193 certs_8 gaps_8 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_9 : List (ℕ × ℕ × List ℕ) := [
  (3072683,2,[2,17,90373]),
  (30640794876001,17,[2,2,2,2,2,3,3,5,5,5,277,3072683]),
  (79000000000102148744632299203,2,[2,11,1163,2141,4513,10429,30640794876001]),
  (1444181,2,[2,2,5,163,443]),
  (138901328581,2,[2,2,3,5,7,229,1444181]),
  (14823827588821483,2,[2,3,3,7,7,11,11,138901328581]),
  (996041052022368670658803,2,[2,3,3,7,11,48479,14823827588821483]),
  (79000000000102148744632301143,3,[2,3,13219,996041052022368670658803]),
  (304784021,2,[2,2,5,1153,13217]),
  (998138369,3,[2,2,2,2,2,2,2,2,2,179,10891]),
  (298141871,22,[2,5,13,23,99713]),
  (25640200907,2,[2,43,298141871]),
  (15600350800200591840837572687,5,[2,304784021,998138369,25640200907]),
  (76285439,29,[2,73,401,1303]),
  (152570879,13,[2,76285439]),
  (59082390814411961039969,3,[2,2,2,2,2,17,19,31,53,73,239,1307,152570879]),
  (15600350800200591840837574637,3,[2,2,11,17,353,59082390814411961039969]),
  (4707737,3,[2,2,2,11,61,877]),
  (4765264787,2,[2,45497,52369]),
  (12389527817,3,[2,2,2,13259,116803]),
  (6670605040015867559498340553,10,[2,2,2,3,4707737,4765264787,12389527817]),
  (47574701,2,[2,2,5,5,389,1223]),
  (5227245883,2,[2,3,3,29,41,467,523]),
  (8763330220425173507,2,[2,5867,142873,5227245883]),
  (6670605040015867559498342513,3,[2,2,2,2,47574701,8763330220425173507]),
  (14475569,3,[2,2,2,2,17,19,2801]),
  (3795511,12,[2,3,5,126517]),
  (13132468061,2,[2,2,5,173,3795511]),
  (15706431800957,2,[2,2,13,23,13132468061]),
  (2481616224551207,5,[2,79,15706431800957]),
  (79000000000235471303514702281,6,[2,2,2,5,54979,14475569,2481616224551207]),
  (2280451,3,[2,3,5,5,23,661]),
  (1845827,2,[2,17,233,233]),
  (45796939213237,2,[2,2,3,41,211,239,1845827]),
  (2506504219818372717289,7,[2,2,2,3,2280451,45796939213237]),
  (35111111111215765023784313,3,[2,2,2,17,103,2506504219818372717289]),
  (79000000000235471303514704251,11,[2,3,3,5,5,5,35111111111215765023784313]),
  (1504319,11,[2,79,9521]),
  (156449177,3,[2,2,2,13,1504319]),
  (15413432527,3,[2,3,3,25793,33199]),
  (202559182021911143437,5,[2,2,3,7,156449177,15413432527]),
  (8051230000019922137852468729,3,[2,2,2,19,19,13763,202559182021911143437]),
  (10190222767,3,[2,3,3,3,19,167,59473]),
  (7023589,7,[2,2,3,11,13,4093]),
  (196660493,2,[2,2,7,7023589]),
  (393320987,2,[2,196660493]),
  (3132408340469,2,[2,2,11,181,393320987]),
  (6264816680939,2,[2,3132408340469]),
  (8051230000019922137852470709,2,[2,2,41,769,10190222767,6264816680939]),
  (15780007,3,[2,3,3,11,79697]),
  (1969266107,2,[2,2203,446951]),
  (685245298027055418345996361,19,[2,2,2,3,3,3,3,5,1373,4957,15780007,1969266107]),
  (6451516189,6,[2,2,3,3,3,3,13,13,59,1997]),
  (417592346869,6,[2,2,3,3,19,3659,166853]),
  (685245298027055418345998351,7,[2,5,5,5087,6451516189,417592346869]),
  (717039571,3,[2,3,5,13,41,44843]),
  (703698425141085609906883,5,[2,3,389,491,3739,229037,717039571]),
  (79000000000038834910586313113,3,[2,2,2,14033,703698425141085609906883]),
  (2058143,5,[2,179,5749]),
  (152302583,5,[2,37,2058143]),
  (54563933,2,[2,2,373,36571]),
  (37976497369,19,[2,2,2,3,29,54563933]),
  (416678129132669,2,[2,2,13,211,37976497369]),
  (79000000000038834910586315113,10,[2,2,2,3,51869,152302583,416678129132669]),
  (20100079,17,[2,3,3,857,1303]),
  (2293957,2,[2,2,3,3,7,9103]),
  (36703313,3,[2,2,2,2,2293957]),
  (117023202277761419159087,5,[2,7,53,313,683,20100079,36703313]),
  (3505313001028065549491291999,7,[2,17,881,117023202277761419159087]),
  (32516059,2,[2,3,919,5897]),
  (590981908577603,2,[2,53,277,619,32516059]),
  (1395013977161249036707,2,[2,3,3,3,3,3,3,1619,590981908577603]),
  (3505313001028065549491294009,3,[2,2,2,13,37,653,1395013977161249036707]),
  (1736149,2,[2,2,3,149,971]),
  (559039979,2,[2,7,23,1736149]),
  (1118079959,17,[2,559039979]),
  (181128953359,3,[2,3,3,3,3,1118079959]),
  (3340750527267809,3,[2,2,2,2,2,433,357653,674131]),
  (29045119029002190435029780689,11,[2,2,2,2,3,181128953359,3340750527267809]),
  (36713227,2,[2,3,11,556261]),
  (29045119029002190435029782709,2,[2,2,37,43,151,4373,365291,515377,36713227]),
  (11309113,11,[2,2,2,3,3,3,41,1277]),
  (1158551,7,[2,5,5,17,29,47]),
  (3005893008929,3,[2,2,2,2,2,89,911,1158551]),
  (1232416133660891,6,[2,5,41,3005893008929]),
  (2681804411030606193859004129,6,[2,2,2,2,2,7,859,11309113,1232416133660891]),
  (5263933,2,[2,2,3,438661]),
  (1063314467,2,[2,101,5263933]),
  (4661729,3,[2,2,2,2,2,145679]),
  (9323459,2,[2,4661729]),
  (1678222621,2,[2,2,3,3,5,9323459]),
  (2681804411030606193859006159,11,[2,3,7,449,79693,1063314467,1678222621])
]

set_option maxHeartbeats 0 in
private def gaps_9 : List (ℕ × ℕ × List ℕ) := [
  (194,79000000000102148744632299203,[1399,1451,1459,1489,1607,1613,1619,1733,1747,1789,1913,1997,2087,2129,2309,2729,2909,2917,3727,4051,4463,4603,4723,4919,5087,5443,5501,5827,5849,6073,6397,6959,7151,7393,7499,7879,7919,8423,9623,9749,10867,10973,11213,13163,13177,13241,15227,15299,15679,16661,17491,18379,19417,19759,20479,21283,21499,22643,28447,30971,31583,31849,37693,38653,38833,47161,49801,50971,51151,67939,85061,85751,88169,90619,117023,121283,199109,200903,201451,215693,328687,385397,425281,433117,469099,482759,580487,582511,599491,602317,698507,699053,715301,737411,815501,1209139,1347127,1464917,2845967,3099757,3682429,3997979,4205027,4477849,5847419,6918179,7601597,9028927,11492513,12948629,13419467,14722079,21310819,24055331,34866947,44467279]),
  (195,15600350800200591840837572687,[1319,1327,1373,1381,1447,1597,1777,1811,2381,2417,2753,2851,3359,3461,3877,4013,4133,4273,4283,4397,5417,5581,6469,6521,7019,7393,7489,7699,8423,8521,8821,9341,11261,11863,12049,13967,14897,15427,16249,17627,20431,21649,21893,22637,25997,26683,30403,31567,35521,37321,37799,46091,59921,63347,74149,80783,84967,85159,103007,153953,160621,166693,185401,197381,199033,237973,242371,262643,287141,337343,363577,394747,407137,414397,429119,533959,658351,829453,854999,1069547,1206767,1222493,1559617,1728269,2463583,2970599,3680123,3685571,4037741,13558159,44352701,88183477,111082039]),
  (196,6670605040015867559498340553,[1423,1451,1459,1481,1493,1543,1571,1627,1693,1741,2003,2069,2213,2339,2381,2423,2521,2557,2591,2791,3037,3391,3613,3617,3851,3881,4327,4703,4973,5653,6037,6481,6961,7841,7877,8387,10667,10853,11903,12323,13151,13757,14173,17351,20507,21961,22349,26783,31721,34897,37507,42089,42407,47857,51787,60077,61141,67531,71249,83869,86531,87691,97919,98411,104789,106349,108203,131687,135781,141061,159553,163979,165749,168533,204679,217219,224717,227567,263737,276503,280843,304981,325673,367889,449083,482243,599993,666301,692147,747497,867011,986149,1193459,1577567,1712621,1721197,2200589,2243359,2905601,2980909,3383617,5756197,8111767,9169889,9253243,10928669,15024563,24946261,34922429,37905599,47619097]),
  (197,79000000000235471303514702281,[1319,1399,1439,1453,1531,1669,1693,1901,1931,2063,2081,2339,2341,2707,2957,3307,3559,3673,4073,4421,4447,4561,4679,4943,5347,5407,5623,6217,6607,7121,7229,8053,8233,8467,10729,11093,12601,13033,13163,14243,15173,15461,19289,19501,20849,21391,21559,21943,22621,23201,25771,30781,42589,42689,42979,50231,51157,55021,63823,72251,82457,83243,90217,113177,114493,116131,122477,129499,184859,271003,273283,306853,311407,357047,395137,526601,546253,670001,761347,879181,974539,1944583,2084767,2722801,2885639,3098633,4886263,6827011,7302793,7548907,9091289,9733387,10414609,10700297,15319553,23054951,29467927,44785823,60768647,63186719,67751561,72556723,85411303,98792303]),
  (198,8051230000019922137852468729,[1277,1297,1409,1429,1447,1489,1553,1609,1621,1627,1747,1753,1831,1847,1861,1931,2081,2207,2221,2347,2411,2719,2897,3067,3257,3329,4019,4139,4253,4523,4903,4969,5023,5281,5443,5987,6317,6689,7853,8039,8737,9839,10133,10159,10399,10607,12239,12547,12893,14323,15619,19157,19697,25583,30427,34213,34603,38791,45281,46451,49783,63949,74317,77521,81901,97373,121327,122203,140741,145969,147481,148949,191903,210283,226487,272933,284881,298043,314059,373213,456821,467729,506119,534799,633037,704117,704783,1342799,1430119,1471279,1784603,2576641,3844987,3961981,4710227,5376083,8151391,9468523,14853823,16555153,115314937]),
  (199,685245298027055418345996361,[1297,1307,1361,1409,1433,1531,1549,1553,1789,1889,1997,2017,2141,2683,2971,3343,3407,3491,3559,3677,3847,3889,4231,4349,4357,4423,4831,5167,5233,6833,6883,6971,7069,7187,7247,7603,8017,8623,8893,10009,12553,13109,14561,15887,20807,25969,32303,32887,36131,37171,40231,45631,56443,56911,62081,62099,62467,64063,74099,74189,98017,100459,102653,106957,118253,118583,127189,128099,140401,153113,160663,273919,301877,319567,388177,394501,419711,465947,536017,620909,652373,723829,1146083,1329709,1597457,1670269,1692683,2092687,2113609,2379857,2424481,2782501,2849351,3249149,4102909,4681337,5074213,5727739,6385037,7362463,7796363,10117297,11760667,14463833,18231119,18853183,25397293,35000509]),
  (200,79000000000038834910586313113,[1327,1399,1453,1459,1481,1511,1571,1579,1607,1619,1663,1867,1901,1951,1979,2029,2153,2237,2333,2339,2383,2473,2633,2801,3449,3881,3889,3947,4241,4517,4703,4789,5147,5209,6043,6311,6451,7039,7853,8161,9257,9433,10837,10861,11863,12049,12113,12641,12853,16073,16223,18397,19751,20327,21859,28547,29927,31957,39791,44383,46877,49807,54277,54973,55333,61909,64231,65587,74381,86743,106217,117431,122399,156109,158923,164893,180077,209327,234149,243479,284539,297403,411067,428143,603923,712169,814213,1874263,1892861,2472131,3086423,3387899,3564569,4524691,7537657,9435347,15662887,18364513,51480089,51938917,56142589,68515987,1063464551]),
  (201,3505313001028065549491291999,[1361,1543,1597,1609,1613,1657,1667,1697,1847,1861,1867,2239,2339,2551,2593,2711,2801,3121,3271,3457,3557,3617,3623,4079,4201,4241,4373,4447,4457,4639,6173,6301,6907,7103,7723,9521,9623,10141,10211,12149,12619,13339,13697,14009,14249,14843,14891,15679,16067,16901,17683,17977,18973,19927,25463,25633,26003,27739,28771,35729,43721,47717,48491,50839,53629,56171,60617,87013,97987,102953,132299,139663,151339,151651,184559,191969,192883,212579,240271,248701,272659,303553,449629,500839,530027,544031,642673,819899,862943,931691,1589657,1598827,3041191,3314477,3434203,4136663,4907587,4977541,5500009,5853059,8253221,10282469,10951373,11138837,57897293,61499003]),
  (202,29045119029002190435029780689,[1303,1319,1429,1439,1553,1721,1907,1931,2017,2251,2281,2351,2459,2551,2657,2687,2801,3023,3391,3517,3607,3767,4049,4159,4639,4783,5779,5791,5923,7019,7127,7487,7499,8069,9791,9883,11159,11287,12373,12539,13841,13901,15017,15149,18413,19157,22157,23911,24851,26839,26959,32377,37907,43201,49297,49789,50833,52859,55501,56591,66541,69911,71171,77479,81401,126631,127979,132019,136607,138797,144847,149323,166741,187823,188171,222553,241877,252253,255179,297719,376417,410983,640853,647861,724573,957169,1312669,1330541,1405979,1976239,1985771,2310703,2371189,2432987,4297621,5054251,5719013,6078659,7352671,8369089,9748883,33055783,33936187,56225651,60548263,64119047,158226169]),
  (203,2681804411030606193859004129,[1277,1279,1307,1423,1447,1459,1549,1553,1571,1609,1627,1871,2029,2087,2153,2297,2333,2371,2383,2467,2689,3011,3061,3637,4423,4909,4987,5009,5303,5333,5501,5869,6029,7297,7499,8167,8627,9613,11821,14029,15541,15739,15919,16993,18127,18461,19489,20407,26891,30859,31249,35117,47149,49481,59879,63493,65203,68473,74311,76543,87691,89363,99709,110909,115781,124513,128311,142607,148723,164093,176329,186283,210403,219809,235231,251833,275309,281207,283001,288653,334637,366031,388823,392519,420353,463919,528137,785809,1012229,1159049,1876781,2239301,2385329,2489849,2711057,3669277,4319383,5432087,5651273,7067681,9820957,12703081,18190451,24610451,35433701,40996031,51783047,95870161,111107179,281910019,484229881])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_9_ok : checkChunk 194 203 certs_9 gaps_9 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_10 : List (ℕ × ℕ × List ℕ) := [
  (4073453,2,[2,2,229,4447]),
  (45057663967,3,[2,3,7,6073,176651]),
  (55771475305073261,2,[2,2,5,199,311,45057663967]),
  (8072248000022287004415958957,6,[2,2,3,3,3,7,47,4073453,55771475305073261]),
  (2061986921,3,[2,2,2,5,7,179,41141]),
  (8072248000022287004415960997,6,[2,2,3,11,11,29,631,683,7459,28921,2061986921]),
  (2114977,5,[2,2,2,2,2,3,22031]),
  (12689863,3,[2,3,2114977]),
  (54699019,2,[2,3,11,11,59,1277]),
  (2014759,3,[2,3,3,173,647]),
  (1204825883,2,[2,13,23,2014759]),
  (4742194675489,13,[2,2,2,2,2,3,41,1204825883]),
  (79000000000145886468657243193,5,[2,2,2,3,12689863,54699019,4742194675489]),
  (6429221,2,[2,2,5,7,19,2417]),
  (1899481,17,[2,2,2,3,5,11,1439]),
  (3011003,2,[2,673,2237]),
  (36132037,6,[2,2,3,3011003]),
  (6143823645208796405401,17,[2,2,2,3,5,5,149197,1899481,36132037]),
  (79000000000145886468657245243,2,[2,6429221,6143823645208796405401]),
  (1761379,3,[2,3,163,1801]),
  (195967504783,7,[2,3,3,7,883,1761379]),
  (1959675047831,7,[2,5,195967504783]),
  (74467651817579,2,[2,19,1959675047831]),
  (197204044060883626537,5,[2,2,2,3,7,11,1433,74467651817579]),
  (233727810653311761240664697,3,[2,2,2,148151,197204044060883626537]),
  (79000000000819375299344667587,2,[2,13,13,233727810653311761240664697]),
  (3171757987,2,[2,3,3,3,3,3,3,3,3,3,3,107,251]),
  (79000000000819375299344669647,5,[2,3,3,17,17,31,4483,157049,219377,3171757987]),
  (79172524799,7,[2,29,271,1361,3701]),
  (1108415347187,2,[2,7,79172524799]),
  (69331635674863,3,[2,3,11,17,70207,880153]),
  (79000000000368551475082871669,2,[2,2,257,1108415347187,69331635674863]),
  (3624091,3,[2,3,5,107,1129]),
  (47433617878039,6,[2,3,7,281,1109,3624091]),
  (153916303112855434243,2,[2,3,3,7,7,13,283,47433617878039]),
  (79000000000368551475082873739,2,[2,1667,153949,153916303112855434243]),
  (1527727207,10,[2,3,23,2339,4733]),
  (1438463146651,3,[2,3,5,5,55871,171641]),
  (10909452021473799353353,5,[2,2,2,3,13,179,135799,1438463146651]),
  (100000000000000029058658308650427,2,[2,3,1527727207,10909452021473799353353]),
  (2122009,11,[2,2,2,3,7,17,743]),
  (38196163,2,[2,3,3,2122009]),
  (2912860387,2,[2,3,3,3,1237,43607]),
  (29128603871,22,[2,5,2912860387]),
  (561797752808988927295833194677,5,[2,2,3,3,3,3,3,14437,35983,38196163,29128603871]),
  (100000000000000029058658308652507,2,[2,89,561797752808988927295833194677]),
  (38147297,3,[2,2,2,2,2,11,29,37,101]),
  (7085097471811,3,[2,3,5,41,151,38147297]),
  (921317734844415197,2,[2,2,19,29,59,7085097471811]),
  (79000000000634076633228943619,2,[2,47,6151,148301,921317734844415197]),
  (1749211,2,[2,3,5,199,293]),
  (76598071651,2,[2,3,3,5,5,41,1151,3607]),
  (31098817090307,2,[2,7,29,76598071651]),
  (34395291701879543,5,[2,7,79,31098817090307]),
  (2194444444462057684256359603,5,[2,3,6079,1749211,34395291701879543]),
  (79000000000634076633228945709,2,[2,2,3,3,2194444444462057684256359603]),
  (1347149,2,[2,2,11,17,1801]),
  (3868756121455864326067691,2,[2,5,109,593,2039,2677,813971,1347149]),
  (79000000000128749538302250221,2,[2,2,5,1021,3868756121455864326067691]),
  (17521573,2,[2,2,3,19,31,37,67]),
  (26308301,2,[2,2,5,5,263083]),
  (589569025411,3,[2,3,3,3,5,83,26308301]),
  (79000000000128749538302252321,3,[2,2,2,2,2,5,11,37,117437,17521573,589569025411]),
  (4498759,3,[2,3,3,11,22721]),
  (17599145209,11,[2,2,2,3,163,4498759]),
  (95313274631450111,11,[2,5,541579,17599145209]),
  (7518175376825709570721937,3,[2,2,2,2,7,19,101,367,95313274631450111]),
  (40149086419601032049239238502991,3,[2,3,5,13,13693,7518175376825709570721937]),
  (105184657,5,[2,2,2,2,3,3,3,3,277,293]),
  (9668182679,7,[2,7,11,61,67,15361]),
  (3817009777348138526443,5,[2,3,3,7,17,19,73,132887,9668182679]),
  (40149086419601032049239238505101,2,[2,2,5,5,105184657,3817009777348138526443]),
  (39031177,7,[2,2,2,3,727,2237]),
  (2036893,2,[2,2,3,11,13,1187]),
  (1939611124754939,2,[2,23,37,559483,2036893]),
  (4216714585217237387,2,[2,1087,1939611124754939]),
  (506005750226068486441,13,[2,2,2,3,5,4216714585217237387]),
  (79000000000365876433603084229,2,[2,2,39031177,506005750226068486441]),
  (42629311,3,[2,3,3,5,473659]),
  (102432311,7,[2,5,17,602543]),
  (4653241049,3,[2,2,2,1223,475597]),
  (51477361303226497813,5,[2,2,3,3,3,102432311,4653241049]),
  (79000000000365876433603086349,2,[2,2,3,3,42629311,51477361303226497813])
]

set_option maxHeartbeats 0 in
private def gaps_10 : List (ℕ × ℕ × List ℕ) := [
  (204,8072248000022287004415958957,[1367,1427,1433,1483,1721,1747,1753,1801,1847,1861,1871,1873,1877,1949,2003,2083,2113,2129,2131,2143,2239,2243,2389,2909,3049,3119,3169,3499,3583,3881,4211,4373,5557,5581,5689,6131,6481,6971,7369,8221,9137,9349,9439,9941,10729,10867,11251,11273,12347,13151,13397,13463,14423,16871,17783,18233,18793,23081,35573,37021,40531,43321,44959,46091,47657,60167,60449,68611,84697,87071,96469,101939,102149,194141,196699,230873,242059,243917,286999,296687,412831,504599,508973,592073,603013,631273,676111,844861,873017,1214617,1327351,1468639,1544171,2208071,2216167,2670973,2683777,2936981,3023623,5215891,6172927,6592123,7039919,10580971,12462353,30844531,66578221,80185099,546465929]),
  (205,79000000000145886468657243193,[1289,1307,1433,1499,1511,1543,1601,1721,1777,1907,2063,2129,2351,2389,2417,2633,2791,2909,3023,3511,3727,3767,3769,3917,3947,4363,4597,4733,4919,4957,5479,5651,6113,6133,6449,6961,7253,7703,8219,10067,13103,13163,18077,19301,22391,22567,24683,24979,28087,29569,29573,29863,30391,30493,30893,34603,34781,36493,37537,46021,51613,58367,68099,68683,69403,74203,88427,134333,148249,150779,160453,185957,186019,255859,275699,307381,539783,570841,572027,770113,965023,995447,1025641,1097423,1272247,1548307,1946809,2169073,3271561,3412207,3543469,3562259,4101247,4104697,4224809,5728153,6139547,45560087,62771237,74987993,212549893]),
  (206,79000000000819375299344667587,[1277,1493,1567,1607,1663,1783,1847,1889,2399,2609,2647,2687,2857,3019,3049,3067,3137,3709,3793,3833,3877,3911,3919,4363,4799,5003,5087,5531,5557,5813,5981,6073,6121,6217,7109,7127,8011,8291,8849,9323,10223,10343,10391,11243,11833,12241,12289,12373,13259,13729,13781,15497,15511,25639,26393,27617,28411,28843,35801,36833,40361,48647,70853,77933,83311,92413,113363,114031,132071,139459,144511,149249,153563,155801,165883,167393,221909,231331,235349,277567,289573,361211,375017,378223,496997,637079,644617,828239,1089427,1210597,1473341,1609141,1825531,2159771,2474929,2512639,3609493,3736199,4036229,5113519,5432893,5949037,6001741,8028347,13014403,13867361,19365461,22104113,27202561,27794911,29667733,31509851,36506377,47338789,50385983,52152241]),
  (207,79000000000368551475082871669,[1277,1283,1301,1327,1381,1523,1553,1597,1619,1637,1667,1693,1861,1901,2089,2339,2371,2389,2423,2521,2689,2791,2969,3121,3217,3221,3631,4951,5107,5147,5237,5851,5857,6121,6551,6701,7309,7541,9833,11489,11779,12577,13537,13781,15473,16811,17107,17203,19489,19727,23027,23197,24809,25033,25409,25589,31333,32251,35521,36709,37693,37897,39133,40093,42557,42961,46829,47807,50441,51859,61819,63691,64091,65993,69767,73277,89767,90071,101863,109139,112121,115127,118903,135029,151901,161999,166609,185749,200401,201889,224743,244121,311237,589579,608123,686173,695467,1062793,1686647,2492317,3188291,3732083,4927777,5379581,6219173,8782211,9505901,9915547,20760991,21295663,22186837,29004187,33194507,36155099,69177187,146438189,393488243]),
  (208,100000000000000029058658308650427,[1259,1289,1319,1487,1597,1657,1663,1699,1787,1823,1867,1997,2113,2131,2251,2341,2467,2503,2579,2671,2683,2833,2879,2963,3037,3137,3163,3697,3767,3947,4001,4091,4201,4261,4937,4943,5281,5657,6029,6299,7411,7507,9587,9929,11423,13421,13789,14251,14461,14557,15559,16661,16979,17467,17483,17881,20269,23677,30169,32831,33619,36497,37003,38461,42379,46351,46723,63313,77893,84349,87833,101411,102233,108967,114473,148073,202187,205529,245741,303749,314599,368513,396119,421907,435541,467531,472687,540809,678949,730783,845489,1060481,1257239,1359313,1523563,1552987,1651207,2002661,2468117,2609767,2851951,4484099,7337521,7610293,7741193,8278561,9440987,14140339,17935793,28789183,50470373,52812629,151719961]),
  (209,79000000000634076633228943619,[1423,1439,1483,1487,1511,1523,1531,1579,1621,1697,1783,1867,1933,1973,2069,2137,2221,2251,2293,2347,2411,2689,2731,2887,2917,2963,3307,3391,3571,3697,3727,3767,3917,3929,4027,4451,4583,4789,5441,5471,5501,5557,5573,6311,6337,6689,7019,7193,9241,9631,10111,10253,10909,11059,11677,11789,15161,21023,22039,23687,24043,29251,30013,34631,35677,37363,47947,53899,70877,82373,96289,99367,119227,158429,179233,250433,261587,350803,364411,412627,511151,543203,754861,913933,965551,975509,1169353,1192027,1259017,1476659,1845119,2116633,2377471,3038389,6742961,7055701,9945421,10314407,10412309,10620823,32926007,34461347,41991413,64804907,118125599,290138671]),
  (210,79000000000128749538302250221,[1303,1307,1321,1361,1381,1409,1429,1483,1637,1667,1723,1789,1831,1847,1913,1979,2273,2381,2417,2423,2467,2477,2549,2551,2609,2713,2801,2861,3037,3217,3307,3319,3929,4021,4027,4157,4231,4447,4871,5147,5179,5233,5437,5779,7213,7321,7741,7949,8171,9533,10789,11587,12323,14423,14479,14771,14783,16141,19421,19963,20551,21383,23297,23977,24683,25849,27749,28867,30841,33287,38189,41177,48281,50321,52121,71887,78479,79633,82837,87133,89501,102811,104759,152959,157141,157523,177677,179897,229979,244351,255523,431533,442237,483767,628939,702517,707191,795937,891659,997681,1219919,1376423,1423187,1467217,2722361,4041949,4708969,4774993,4919573,5007733,6018713,6081451,11340829,13635497,15050173,18842519,20687087,24299701,25750849,79779611,80486479,1050612209]),
  (211,40149086419601032049239238502991,[1279,1289,1297,1301,1321,1427,1459,1531,1597,1637,1669,1747,1889,2039,2393,2521,2683,2789,2917,3023,3079,3191,3347,3461,3701,3797,3911,3943,4229,4813,5039,5659,5783,7013,7681,7757,7823,8543,9109,9157,10531,10987,11399,13339,13399,13417,13619,14957,16301,16361,17609,18757,19051,20201,20789,21019,22283,23567,26029,28477,31051,46727,49747,53173,54163,55103,60919,65479,98893,108707,110681,145207,160357,224233,237137,271289,294997,331339,351763,386641,399871,501013,560029,614071,676421,807337,937511,2230691,2712119,3025837,4225099,4902913,9576811,10121003,10976111,11063863,16138511,17320777,17713469,20204827,34192589,57085619,84937159]),
  (212,79000000000365876433603084229,[1259,1447,1471,1489,1511,1571,1627,1759,1811,1879,1987,2039,2069,2083,2111,2141,2161,2357,2371,2389,2503,2753,2857,2909,2927,3083,3163,5647,6197,6361,6983,7193,7207,7547,7583,7591,10093,10271,11681,12437,14543,14869,15413,15569,16747,19991,20021,20959,21019,22447,25523,28859,31039,31517,31643,34211,42409,44839,46457,47137,51647,70951,88037,89963,108007,120767,141907,147137,164627,169313,202127,204437,207401,231067,265247,290737,290821,297623,332053,379549,415159,427043,432793,559591,562043,652573,795727,908759,1091729,1156483,1192183,1392497,1435571,1795621,1800493,3737077,4412381,5125733,5551603,5628839,5745347,6819383,10082273,22153909,39163307,40453423])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_10_ok : checkChunk 204 212 certs_10 gaps_10 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_11 : List (ℕ × ℕ × List ℕ) := [
  (1325867,2,[2,643,1031]),
  (8077433233,5,[2,2,2,2,3,11,59,383,677]),
  (242322996991,6,[2,3,5,8077433233]),
  (4521777371028567713764440121,11,[2,2,2,3,5,8117,14449,1325867,242322996991]),
  (4161449819,2,[2,23887,87107]),
  (299624386969,11,[2,2,2,3,3,4161449819]),
  (146858629,10,[2,2,3,7,643,2719]),
  (6707327303689,7,[2,2,2,3,11,173,146858629]),
  (4521777371028567713764442251,3,[2,3,3,5,5,5,299624386969,6707327303689]),
  (666463009,29,[2,2,2,2,2,3,47,147709]),
  (3670908023141686013,2,[2,2,7,239,673,1223,666463009]),
  (79000000000700985254196432871,3,[2,3,5,29,2591,9547,3670908023141686013]),
  (7728311,13,[2,5,197,3923]),
  (8580651608242311655153,5,[2,2,2,2,3,23,89,283,2213,18043,7728311]),
  (108219178083152034594789637,2,[2,2,3,1051,8580651608242311655153]),
  (79000000000700985254196435011,2,[2,5,73,108219178083152034594789637]),
  (1005467,2,[2,7,11,6529]),
  (13538687559559,6,[2,3,7,23,53,263,1005467]),
  (1863509,2,[2,2,373,1249]),
  (3727019,2,[2,1863509]),
  (111810571,10,[2,3,5,3727019]),
  (483692530147,2,[2,3,7,103,111810571]),
  (75456034702933,5,[2,2,3,13,483692530147]),
  (100000000000000076614903019112737,6,[2,2,2,2,2,7,19,23,13538687559559,75456034702933]),
  (10368881,3,[2,2,2,2,5,31,37,113]),
  (27972500921,15,[2,2,2,5,7,13,41,187433]),
  (2786307977024728747,3,[2,3,101,164371,27972500921]),
  (100000000000000076614903019114887,6,[2,3,576883,10368881,2786307977024728747]),
  (118720097,3,[2,2,2,2,2,11,367,919]),
  (796589772968441299,10,[2,3,7,11,31,431,1087,118720097]),
  (44330220865693758289351,7,[2,3,5,5,7,53,796589772968441299]),
  (39500000000167766386143315041,3,[2,2,2,2,2,5,5569,44330220865693758289351]),
  (79000000000335532772286630083,2,[2,39500000000167766386143315041]),
  (35898931,3,[2,3,3,3,5,31,4289]),
  (32271122407,3,[2,3,17,53,137,43573]),
  (1007893953025858817791,12,[2,3,5,29,35898931,32271122407]),
  (79000000000335532772286632243,2,[2,137,286063,1007893953025858817791]),
  (18921989,2,[2,2,191,24767]),
  (37843979,2,[2,18921989]),
  (800332147,3,[2,3,3,31,821,1747]),
  (216640308207137,3,[2,2,2,2,2,11,769,800332147]),
  (100000000000000046751366836305459,2,[2,3,3,3,7,277,116491,37843979,216640308207137]),
  (1319623,6,[2,3,219937]),
  (8617547,2,[2,7,615539]),
  (314639364029,2,[2,2,11,17,101,107,38923]),
  (100000000000000046751366836307629,2,[2,2,7,37,53,509,1319623,8617547,314639364029]),
  (43692851,2,[2,5,5,29,30133]),
  (28384399,6,[2,3,3,3,7,61,1231]),
  (207717031883,2,[2,3659,28384399]),
  (415434063767,5,[2,207717031883]),
  (45774078693102505542793,5,[2,2,2,3,71,3259,19841,415434063767]),
  (100000000000000125120396433642151,11,[2,5,5,43692851,45774078693102505542793]),
  (196209073,5,[2,2,2,2,3,3,277,4919]),
  (1177254439,3,[2,3,196209073]),
  (645450409,11,[2,2,2,3,3,359,24971]),
  (31114800179603889239,14,[2,7,19991,172243,645450409]),
  (100000000000000125120396433644331,3,[2,3,5,7,13,1177254439,31114800179603889239]),
  (32623937,3,[2,2,2,2,2,2,23,37,599]),
  (2876682287,5,[2,61,4231,5573]),
  (7701306297578410083757369,31,[2,2,2,3,23,47,3163,32623937,2876682287]),
  (79000000000559330639183091203,2,[2,23,223,7701306297578410083757369]),
  (1079568151,15,[2,3,5,5,739,9739]),
  (3477101,3,[2,2,5,5,11,29,109]),
  (484144589039,11,[2,11,6329,3477101]),
  (3205037179438181,2,[2,2,5,331,484144589039]),
  (79000000000559330639183093393,3,[2,2,2,2,1427,1079568151,3205037179438181]),
  (89443187,2,[2,7,709,9011]),
  (206959012671821,2,[2,2,5,115693,89443187]),
  (75891923,2,[2,4153,9137]),
  (56552839613449,19,[2,2,2,3,61,509,75891923]),
  (226211358453797,2,[2,2,56552839613449]),
  (80531243609551733,2,[2,2,89,226211358453797]),
  (100000000000000326225482704894759,3,[2,3,206959012671821,80531243609551733]),
  (11372561,3,[2,2,2,2,5,142157]),
  (5653771122682519,6,[2,3,11,1481,1619,1889,18913]),
  (21431633090441561557111595563,2,[2,3,73,761,11372561,5653771122682519]),
  (100000000000000326225482704896959,7,[2,2333,21431633090441561557111595563])
]

set_option maxHeartbeats 0 in
private def gaps_11 : List (ℕ × ℕ × List ℕ) := [
  (213,4521777371028567713764440121,[1279,1289,1301,1307,1399,1439,1483,1543,1657,1669,2207,2293,2437,2767,2789,2803,2819,3313,3371,3769,3797,3823,3931,4139,4519,4591,5081,5107,5273,5413,5839,5923,7283,8861,8963,9173,9551,9721,9833,9883,10529,10597,10631,12281,12763,13127,14731,15091,15809,17099,17291,19501,21341,22643,22877,23663,24121,24509,30697,32369,32491,36013,38053,41957,42953,52057,53891,56041,57713,66947,90749,105173,111539,130657,131041,140939,167449,170537,174241,201037,216401,253879,357197,414503,419351,482483,504767,554951,698903,708647,936953,957097,967349,1442939,1457051,1786639,1806313,3841063,6117341,10400639,22011149,22464049,23597809,26128811,34180099,43245001,44016431,47731571]),
  (214,79000000000700985254196432871,[1321,1399,1459,1493,1543,1597,1619,1657,1697,1721,1907,2017,2273,2803,3061,3079,3463,3671,3677,3931,3967,4051,4703,4909,5039,5387,5527,5563,5849,6217,6791,7541,7583,8093,8167,8219,8969,10223,10427,11083,11831,12409,13121,14549,15073,15541,17987,21001,21647,23099,23887,24001,24767,25343,25373,25847,26017,32563,34231,35281,36787,39827,44029,45817,52757,59771,60037,68819,72679,78059,85009,86083,120691,128693,138191,174143,182851,227207,248309,249871,260191,279421,286687,311173,315517,339091,341303,399181,412637,412949,475649,588037,613189,693659,778759,1108781,1529249,2088349,2205293,3119759,3162673,3657319,3860947,3969899,5156153,5769553,6190487,6678461,8506643,9838397,12782647,13321279,16113173,17171059,25528829,29065469,34390891,60540563,138201677,913721873]),
  (215,100000000000000076614903019112737,[1301,1327,1367,1399,1409,1487,1523,1543,1553,1663,1723,1879,1931,2027,2053,2069,2153,2161,2203,2207,2213,2339,2423,2699,2713,2741,2843,3539,3671,3821,4019,4027,4079,4423,4483,4597,4951,5021,5701,5711,6047,6299,6449,6469,6689,7193,8423,8693,9601,10093,10111,11699,11863,13633,13679,14639,15451,17209,17431,18757,18869,21647,22073,23003,23039,24113,26987,31189,31531,33773,33829,41183,44101,66841,70729,81547,94651,100313,125777,126023,128111,134753,150383,163109,179041,189859,198941,211241,232513,300749,316759,337261,359701,506047,586051,769871,775091,1238647,1558201,1711763,3321541,4987331,5272153,6242143,6567413,6689869,7829551,10529767,11476013,13023191,18753913,21103937,30857609,31644857,38820869,125930939,393774217,2740086017]),
  (216,79000000000335532772286630083,[1277,1303,1523,1531,1627,1753,1759,1823,1873,2207,2293,2371,2503,2687,2803,2927,2939,3079,3457,3539,3761,3803,3847,3853,4129,4591,4909,6163,6761,6899,7019,7211,7283,7457,7901,9323,9649,13003,15817,17387,23887,26479,26681,29599,30557,32099,32429,34537,39157,40351,44531,51449,51817,53569,62273,62687,66851,66931,69383,70501,72251,84869,88007,90281,98627,100741,102611,107581,109517,122921,152443,174431,194071,206447,213091,340877,459467,491653,532811,535013,664693,848173,953081,1163641,1303493,1386053,1495321,2372581,3456517,3562043,3800477,4842083,4873993,5215151,6104869,9610813,17045393,171201341,214617769,241909237,460027363]),
  (217,100000000000000046751366836305459,[1259,1361,1481,1489,1511,1549,1637,1759,1811,1879,1907,2017,2027,2137,2269,2411,2437,2621,2753,2857,2957,2971,3019,3257,3343,3391,3469,3491,3511,3671,3697,3733,3793,3803,3947,4057,4327,4409,4861,5279,5417,6199,6961,7001,7759,8081,8443,8699,8839,8999,9833,10429,10939,11909,11981,13457,14323,15313,18797,19739,21011,21323,21893,27773,33199,33349,33359,36913,37987,40039,50111,51361,54787,58243,66107,83089,84421,89501,89753,99689,110233,115693,117437,125329,133919,138967,148853,153529,196523,202613,290837,340481,357689,372013,382807,483839,486583,569011,682733,801037,944873,1092337,1284487,1323131,1559651,1724221,1821401,1939571,2241313,2270669,2275219,2776799,3378889,3605291,4558999,5115493,5355101,6314933,7958077,8032967,8356867,8465581,10288081,11333431,15031103,15562643,34954013,35768797,42553807,54008579,254440727,675436493]),
  (218,100000000000000125120396433642151,[1279,1283,1289,1291,1327,1399,1427,1511,1553,1579,1607,1709,1759,1783,1801,1867,1933,1979,2099,2111,2131,2137,2141,2153,2213,2269,2381,2473,2657,2879,3119,3847,4021,4057,4079,4091,4231,4441,4523,4561,4621,4651,4663,4759,5309,5503,5531,6173,7001,7229,7243,7639,8291,8623,8849,9421,11299,14057,15991,16699,25679,30593,35729,36523,36587,38747,41761,47293,63317,78277,83773,125353,127601,142787,153589,207589,355127,466043,556817,561923,594157,615623,722723,739829,797143,806129,975701,1021697,1111087,1136459,1396607,1853801,2219411,2328281,2702879,3024689,3157303,4420813,4841401,7352581,9881303,10478029,14826211,22611733,29699287,44273569,47507419,49127423,63159073]),
  (219,79000000000559330639183091203,[1291,1327,1381,1439,1451,1489,1549,1627,1699,1709,1723,1747,1949,2113,2161,2309,2351,2467,2477,2521,2633,2741,2801,2903,3037,3121,3221,3299,3413,3833,4349,4423,4441,5059,5279,5381,5407,5477,5779,5813,5839,6917,7351,8101,8317,8353,9463,10007,10427,10531,11393,11821,13313,13691,15031,15373,19541,20233,20389,23297,25037,29833,32057,32083,32411,39827,51439,52369,55949,57527,61511,65479,68521,81677,90821,101921,105667,123631,129469,138889,146719,163483,164377,197683,251443,255917,275939,350767,368411,368801,381917,435221,443701,470243,496703,564973,602383,689951,739027,761407,775513,1457059,1902319,2273101,2437427,3327497,3612241,5108657,6144113,6981157,7988381,13156763,50155913,66805157,83144147]),
  (220,100000000000000326225482704894759,[1283,1301,1367,1439,1553,1613,1697,1753,1933,2099,2137,2153,2237,2383,2389,2411,2477,2789,2897,3499,3877,4027,4093,4357,4363,4481,4493,5477,5683,5851,6089,7121,7589,8597,9629,11257,11467,11491,14323,14387,14947,16253,20663,21587,23669,27509,28817,29921,31799,35509,36587,37057,47129,47701,54217,56053,58067,61637,63737,63949,65713,78497,80191,96157,97423,103981,107713,109199,118801,129893,129937,135851,168769,177953,192497,201119,272759,284833,285643,286987,319691,336223,407287,489409,496477,538651,561277,583997,705461,812347,815693,861901,892763,943781,985597,1070233,1233751,1452751,1531477,1563259,1804129,1917197,2893439,3411503,5059927,5557261,5824571,6076237,8829487,9275093,11381423,14972351,15364051,28486307,32855087,36985397,54336449,87160897,198660797])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_11_ok : checkChunk 213 220 certs_11 gaps_11 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_12 : List (ℕ × ℕ × List ℕ) := [
  (1205093,2,[2,2,7,193,223]),
  (3238171,3,[2,3,5,13,19,19,23]),
  (3874547,2,[2,13,149021]),
  (6696281,3,[2,2,2,5,167407]),
  (38905392611,2,[2,5,7,83,6696281]),
  (100000000000000227873341598591671,11,[2,5,17,1205093,3238171,3874547,38905392611]),
  (8006683,2,[2,3,1021,1307]),
  (3215832016039,11,[2,3,23,83423,279337]),
  (163795187904930427,2,[2,3,13,653,3215832016039]),
  (28852035222564665452960103,5,[2,11,8006683,163795187904930427]),
  (100000000000000227873341598593881,21,[2,2,2,3,5,17,1699,28852035222564665452960103]),
  (25496473,5,[2,2,2,3,863,1231]),
  (250222386023,5,[2,7,701,25496473]),
  (3631555974251,2,[2,5,5,5,88547,164051]),
  (100000000000000136031316292372837,3,[2,2,17,17,23,4139,250222386023,3631555974251]),
  (1593133,2,[2,2,3,132761]),
  (296385811,3,[2,3,5,7,7,201623]),
  (84958357271971217,3,[2,2,2,2,11,599,2719,296385811]),
  (3872741757885535955729,3,[2,2,2,2,7,11,37,84958357271971217]),
  (100000000000000136031316292375057,3,[2,2,2,2,1013,1593133,3872741757885535955729]),
  (283469447,5,[2,13,13,838667]),
  (1546291,10,[2,3,3,3,3,5,23,83]),
  (17029503800831,11,[2,5,491,2243,1546291]),
  (100000000000000010361619563530269,6,[2,2,3,7,83,283,10499,283469447,17029503800831]),
  (74911368179,2,[2,701,1051,50839]),
  (149822736359,7,[2,74911368179]),
  (151961681,3,[2,2,2,2,5,13,146117]),
  (41715964825418548459,3,[2,3,3,3,31,103,173,9203,151961681]),
  (50000000000000005180809781766249,3,[2,2,2,149822736359,41715964825418548459]),
  (100000000000000010361619563532499,2,[2,50000000000000005180809781766249]),
  (1081142459,2,[2,11,179,293,937]),
  (15135994427,2,[2,7,1081142459]),
  (2815294963423,3,[2,3,31,15135994427]),
  (41302624157741189,2,[2,2,11,149,631,49169,203057]),
  (100000000000000031306527755754421,2,[2,2,5,43,2815294963423,41302624157741189]),
  (1884640061,2,[2,2,5,17,151,36709]),
  (164054148029929,7,[2,2,2,3,3,3,13,31,1884640061]),
  (121544259685825629136823,10,[2,13,157,181499,164054148029929]),
  (128205128205128245264779174047,5,[2,7,59,1277,121544259685825629136823]),
  (100000000000000031306527755756661,6,[2,2,3,5,13,128205128205128245264779174047]),
  (10484533,2,[2,2,3,3,3,193,503]),
  (24596714419,2,[2,3,17,23,10484533]),
  (27548320149281,11,[2,2,2,2,2,5,7,24596714419]),
  (11024633,3,[2,2,2,97,14207]),
  (20599433,3,[2,2,2,7,73,5039]),
  (908404755332357,2,[2,2,11024633,20599433]),
  (100000000000000088894954302926733,2,[2,2,3,3,3,37,27548320149281,908404755332357]),
  (16444859,2,[2,353,23293]),
  (1776044773,2,[2,2,3,3,3,16444859]),
  (9304739009,3,[2,2,2,2,2,2,8233,17659]),
  (441565396659455713,5,[2,2,2,2,2,3,7,70619,9304739009]),
  (1766261586637822853,2,[2,2,441565396659455713]),
  (100000000000000088894954302928983,6,[2,3,3,7,11,23,1776044773,1766261586637822853]),
  (6768263,5,[2,37,91463]),
  (2138835121189141499,2,[2,17,37,683,367789,6768263]),
  (100000000000000132112893921543297,5,[2,2,2,2,2,2,2,3,3,3,37,1307,279751,2138835121189141499]),
  (89038277,2,[2,2,349,63781]),
  (10027837,2,[2,2,3,3,7,13,3061]),
  (81879617,3,[2,2,2,2,2,2,7,13,17,827]),
  (1642150905796859,2,[2,10027837,81879617]),
  (100000000000000132112893921545557,2,[2,2,7,7,67,52081,89038277,1642150905796859]),
  (1972343,5,[2,23,53,809]),
  (45724243955473,10,[2,2,2,2,3,3,199,809,1972343]),
  (151987386907992253,6,[2,2,3,277,45724243955473]),
  (95650942926995482279753727,5,[2,29,113,131,733,151987386907992253]),
  (12817226352217394625486999419,2,[2,67,95650942926995482279753727]),
  (100000000000000112868049569467039,17,[2,47,83,12817226352217394625486999419]),
  (2626061,2,[2,2,5,131303]),
  (23716753,19,[2,2,2,2,3,83,5953]),
  (45418453,2,[2,2,3,367,10313]),
  (2020031115629,2,[2,2,11119,45418453]),
  (100000000000000112868049569469309,6,[2,2,3,3,22079,2626061,23716753,2020031115629]),
  (2534420183,5,[2,7,557,325009]),
  (5113247,5,[2,263,9721]),
  (200459735389,2,[2,2,3,3,3,3,11,11,5113247]),
  (101381217710082266807115851,6,[2,5,5,13,307,2534420183,200459735389]),
  (14801657785672010953838914247,5,[2,73,101381217710082266807115851]),
  (100000000000000106004135704652733,2,[2,2,3,563,14801657785672010953838914247]),
  (18753041,3,[2,2,2,2,5,17,13789]),
  (4063886001243041,3,[2,2,2,2,2,5,7,7,131,211,18753041]),
  (100000000000000106004135704655013,2,[2,2,3,79,281,1201,2521,30509,4063886001243041])
]

set_option maxHeartbeats 0 in
private def gaps_12 : List (ℕ × ℕ × List ℕ) := [
  (221,100000000000000227873341598591671,[1303,1319,1367,1373,1409,1427,1523,1549,1601,1619,1733,1783,1787,1789,1811,1831,1847,1871,1949,1999,2027,2063,2287,2549,2789,2833,2971,3359,3541,3943,4373,4603,4657,4703,5227,5479,5501,5581,6841,7321,7351,7681,7699,7963,8233,8243,9377,10639,13633,15451,16183,16301,16619,16843,17117,19319,27191,27283,28871,30139,31259,31387,36293,37861,40153,41957,42227,53089,71413,73907,79823,86381,92009,96907,105691,106859,152531,168893,181751,186883,187123,207643,214691,223469,238943,260137,262103,277499,337021,346627,395971,433033,521107,534013,600833,631867,765763,766763,852871,1550993,1642231,1722283,2333231,2727209,2960011,3288983,3312457,3688093,3712747,3781781,4078601,4198409,4286357,4896491,5560381,7848961,10215343,12693277,13408519,15638699,21707117,29456633,43073827,64021487,106333081]),
  (222,100000000000000136031316292372837,[1279,1319,1321,1451,1487,1511,1601,1753,1783,1789,1931,2141,2143,2309,2383,2441,2693,2767,2789,2797,3583,3637,3709,3727,3907,4253,5077,5099,5827,5839,5849,6217,6361,6679,7691,7951,8311,10301,10463,10501,10691,11047,11491,13709,15187,15361,15991,16889,17599,18719,19471,19751,20047,20627,21599,32189,36389,39623,43133,49991,52697,54311,54787,56149,65147,65581,68659,70237,77317,86711,93427,94343,109873,130579,136111,154699,165059,243431,259841,264127,293651,314357,330641,338033,344857,366221,373981,393083,401957,498101,555671,639439,647371,664679,733127,903527,1188413,1218433,1237363,1778963,1801727,1824649,2861059,2863849,3079613,3273827,3367171,4333697,4370083,4451611,4696799,4786447,4998211,6562991,9752297,9932141,12735157,16039861,28693571,33837553,33855097,55493857,60815969]),
  (223,100000000000000010361619563530269,[1301,1399,1471,1559,1607,1667,1697,1733,1789,1993,2081,2099,2111,2357,2411,2441,2699,2707,2777,2909,2957,3023,3079,3229,3329,3391,3659,3691,3967,4357,4751,5309,6131,6521,6599,8731,8821,9433,9689,10243,10937,11239,11299,11443,11483,11579,15013,15889,18773,18787,19469,20051,21683,22727,23029,24979,26111,26759,30809,35117,36013,36469,36697,38119,38377,44189,46633,52253,61381,62191,67577,67709,82913,95213,101107,119027,136057,181063,183263,188833,248317,308081,379163,380309,418373,478727,491483,512713,553097,585269,616003,631453,710473,794249,1133851,1206827,1257409,1386929,1555679,1728997,2408317,2441071,2548171,2581081,2644687,2741939,2804729,2889331,2908627,3081703,3124123,3782297,4185029,6868319,8010557,8048311,15638089,20401427,21696953,23600611,215789711]),
  (224,100000000000000031306527755754421,[1259,1277,1279,1373,1447,1451,1459,1481,1483,1493,1531,1601,1607,1627,1721,1871,1873,1933,1987,1997,1999,2089,2179,2297,2383,2687,2953,3187,3217,3637,4111,4211,4457,4507,4523,4679,5119,5309,5323,5639,5879,6551,7451,8719,9187,9883,11689,11863,12703,12853,13567,13931,14947,15919,16453,16993,17497,18133,21121,22549,24049,24533,26881,27127,30347,30389,31159,31859,33083,35027,36563,39019,39343,44501,46589,48407,50723,53831,56053,59557,61961,64301,66571,68771,79817,95083,97579,99131,111263,128173,130469,147089,149159,202751,212981,299171,323101,511507,525979,603859,751321,936379,1008421,1031531,1514719,1527793,1635241,2231461,2821463,3272323,3604099,4410101,5993927,6012763,6949793,8910877,15897769,19204139,20747729,23975023,32125001,46801523,165886993,1239680891]),
  (225,100000000000000088894954302926733,[1361,1373,1777,1789,1867,1933,2017,2029,2113,2203,2269,2371,2377,2437,2459,2543,2551,2887,2909,3067,3163,3557,3617,3631,3637,3923,3931,4339,4409,4463,4817,5153,5237,5737,5953,6277,6679,6971,7411,7477,7753,8111,9613,11467,15973,17789,18617,18757,20023,20113,20407,21493,26993,27103,28513,30859,34729,37339,37783,41521,43487,43649,51217,60373,72823,76079,93889,94291,98467,103681,126359,156971,171811,179989,187211,206351,214783,217727,235447,277829,305119,321617,333791,347099,410519,486721,491651,495211,513169,545747,591937,703211,723127,1108363,1521193,1742197,1794029,2381497,2389001,2657513,3519361,3866713,3963721,4418977,5565641,5587717,5809721,6476681,8067253,9151537,10491119,12738311,15509251,21113119,25805509,35738557,48127427,85849129,642826787]),
  (226,100000000000000132112893921543297,[1277,1283,1307,1481,1483,1583,1601,1667,1669,1693,1699,1877,1993,2729,2749,2917,2957,3049,3347,3539,4217,4339,4567,4703,5011,5347,5477,5657,6427,6703,7351,7451,7577,8377,8689,8783,9319,9403,9497,9803,10847,10853,11149,11321,11411,11423,11633,12241,12277,12401,13241,13829,14159,15541,17737,18553,19861,20747,20981,21211,21467,23291,23293,23399,23687,25439,27253,27851,28429,31721,34897,35617,37243,43133,45677,53617,55619,57347,60017,62743,66947,72973,78041,79549,85229,86939,98779,98963,102859,116639,129193,164729,182177,183511,185833,204749,219169,243233,255767,351059,424247,431203,463189,479909,594571,631847,897649,996871,1122467,1213451,1301711,1416199,1581949,1678013,1769927,1955587,2340979,2935507,3217141,3403529,5934197,7921021,8185301,28891069,28943371,29557861,102970589,213599563]),
  (227,100000000000000112868049569467039,[1259,1301,1427,1451,1523,1579,1607,1693,1777,1823,1847,1951,2161,2239,2357,2441,2549,2693,2753,2801,2857,2861,2917,3079,3163,3529,4057,4093,4243,4259,4409,4931,4987,5051,5581,5743,5851,6473,6661,7789,8237,8681,12641,12697,13633,13649,17489,17569,18143,19763,21089,24019,25261,25997,28771,30881,32413,34381,36683,38803,40471,43651,44549,46021,56663,60353,70619,71261,75797,90697,92189,98443,104933,110563,116099,116707,129509,130783,141269,154043,162229,173981,203213,203789,214939,310781,347041,390367,413683,433847,495307,518473,685679,789623,792377,979921,1002517,1302673,1363541,1397719,2742563,2778481,2867831,4555183,4884683,6207893,6643729,8079101,9505183,9973027,10923779,11128973,12090107,12856387,19653539,27539627,28150637,29878271,45974189,51873907,53530817,136616489]),
  (228,100000000000000106004135704652733,[1439,1447,1453,1531,1549,1619,1621,1667,1733,1747,1801,1949,1999,2251,2341,2459,2591,2633,2707,2953,3011,3457,3853,3967,4003,4271,4517,4871,5087,5281,5431,5449,5903,6029,6971,6977,7159,7699,8171,8663,9239,9281,9533,9791,10151,10223,10687,11083,11383,11423,12163,12743,13033,13151,13187,14081,14797,15679,17483,19477,19777,20123,20611,23417,25589,25849,28289,28537,39461,52571,57203,59699,61667,67213,79087,106243,106663,111119,124133,132347,145969,157271,162473,191039,193433,394201,428023,447179,491783,496897,627787,639167,654223,708803,732439,743891,981769,985951,1065523,1095161,1454441,1695341,2062547,3219311,3375419,3848947,6385261,7873553,8673377,12770843,13458481,13732973,16477961,35715367,39272747,71773861,92966899,127512361])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_12_ok : checkChunk 221 228 certs_12 gaps_12 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_13 : List (ℕ × ℕ × List ℕ) := [
  (50201521,7,[2,2,2,2,3,5,209173]),
  (2064833,3,[2,2,2,2,2,2,7,11,419]),
  (451697614144849,11,[2,2,2,2,3,3,3,83,6101,2064833]),
  (8333333333333337773989249191961,7,[2,2,2,3,5,11,19,14653,50201521,451697614144849]),
  (100000000000000053287870990303533,5,[2,2,3,8333333333333337773989249191961]),
  (3485641,14,[2,2,2,3,5,31,937]),
  (2418851,2,[2,5,5,7,6911]),
  (60811820194589,2,[2,2,1237,5081,2418851]),
  (28682989607541404453,2,[2,2,117917,60811820194589]),
  (100000000000000053287870990305823,5,[2,500107,3485641,28682989607541404453]),
  (11363249,3,[2,2,2,2,13,54631]),
  (227264981,2,[2,2,5,11363249]),
  (1264694971,2,[2,3,5,7,11,547487]),
  (1322046358544909,2,[2,2,261337,1264694971]),
  (1294161756750479779373,3,[2,2,7,34961,1322046358544909]),
  (100000000000000298992030272550421,2,[2,2,5,17,227264981,1294161756750479779373]),
  (99073463,5,[2,43,47,127,193]),
  (1233097,5,[2,2,2,3,191,269]),
  (954032351737,5,[2,2,2,3,32237,1233097]),
  (9540323517371,6,[2,5,954032351737]),
  (114483882208453,2,[2,2,3,9540323517371]),
  (686903293250719,6,[2,3,114483882208453]),
  (100000000000000298992030272552721,17,[2,2,2,2,3,5,7,7,124951,99073463,686903293250719]),
  (38393503,3,[2,3,7,914131]),
  (396198276653,2,[2,2,59,97,1741,9941]),
  (41537446721256038653076402663,5,[2,53,151,170603,38393503,396198276653]),
  (85982514713000000011868153512411,3,[2,3,3,5,23,41537446721256038653076402663]),
  (1070197,2,[2,2,3,101,883]),
  (1797930961,26,[2,2,2,2,3,5,7,1070197]),
  (32362757299,3,[2,3,3,1797930961]),
  (1553412350353,5,[2,2,2,2,3,32362757299]),
  (32666677,2,[2,2,3,7,157,2477]),
  (6069159494502227,2,[2,577,160997,32666677]),
  (85982514713000000011868153514721,7,[2,2,2,2,2,3,5,19,1553412350353,6069159494502227]),
  (982313614663,3,[2,3,23,35603,199933]),
  (5414512644022457,3,[2,2,2,13,53,982313614663]),
  (172187261,2,[2,2,5,7,179,6871]),
  (1244892017539119253,2,[2,2,3,19,3217,9857,172187261]),
  (8412123494621418000037703244464647009,7,[2,2,2,2,2,3,13,5414512644022457,1244892017539119253]),
  (1368506672879,11,[2,587,16453,70849]),
  (1871677,5,[2,2,3,3,51991]),
  (67380373,2,[2,2,3,3,1871677]),
  (523590238777673,3,[2,2,2,11,227,389,67380373]),
  (8412123494621418000037703244464649329,3,[2,2,2,2,7,97,157,6883,1368506672879,523590238777673]),
  (3498043,2,[2,3,583007]),
  (39352983751,6,[2,3,3,5,5,5,5,3498043]),
  (1888943220049,11,[2,2,2,2,3,39352983751]),
  (1122032272709107,2,[2,3,3,3,11,1888943220049]),
  (3628483,3,[2,3,11,13,4229]),
  (341077403,2,[2,47,3628483]),
  (49835287310526917,2,[2,2,11,11,37,41,199,341077403]),
  (8412123494621418000037816523162422361,3,[2,2,2,5,3761,1122032272709107,49835287310526917]),
  (26978051,6,[2,5,5,11,181,271]),
  (43355537105100061,2,[2,2,3,5,53,505367,26978051]),
  (4699815137,3,[2,2,2,2,2,4967,29569]),
  (46076987603149,2,[2,2,3,19,43,4699815137]),
  (923935755418343749,2,[2,2,3,3,557,46076987603149]),
  (8412123494621418000037816523162424691,3,[2,3,5,7,43355537105100061,923935755418343749]),
  (17314441,31,[2,2,2,3,5,11,13,1009]),
  (103886647,3,[2,3,17314441]),
  (1421159,11,[2,197,3607]),
  (8120369,3,[2,2,2,2,507523]),
  (97444429,2,[2,2,3,8120369]),
  (1438572075314115869,2,[2,2,7,7,53,1421159,97444429]),
  (41437872381314257606197887444158151,11,[2,5,5,11,311,1621,103886647,1438572075314115869]),
  (33998869,2,[2,2,3,3,59,16007]),
  (1427952499,2,[2,3,7,33998869]),
  (7745893,2,[2,2,3,7,11,83,101]),
  (9018103032450633073,5,[2,2,2,2,3,7,257,883,15269,7745893]),
  (41437872381314257606197887444160491,2,[2,5,439,733,1427952499,9018103032450633073]),
  (2597047,3,[2,3,79,5479]),
  (297786915557,2,[2,2,13,211,1607,16889]),
  (35224257011893368646864390211,2,[2,5,17851,255149,2597047,297786915557]),
  (7456010135224214288027004617105699023,3,[2,3,3,3,3,487,2683,35224257011893368646864390211]),
  (331468871,13,[2,5,19,23,101,751]),
  (2312521,11,[2,2,2,3,5,7,2753]),
  (169151661067,2,[2,3,73,167,2312521]),
  (1408372913,3,[2,2,2,2,449,196043]),
  (670385506589,2,[2,2,7,17,1408372913]),
  (7456010135224214288027004617105701373,2,[2,2,101,491,331468871,169151661067,670385506589]),
  (417098321,6,[2,2,2,2,5,1163,4483]),
  (1129642398303857,3,[2,2,2,2,19,59,151,417098321]),
  (1805197716577,7,[2,2,2,2,2,3,3,3,6661,313669]),
  (2545328780373571,2,[2,3,5,47,1805197716577]),
  (276052888052034540814577945522618777,3,[2,2,2,11,1091,1129642398303857,2545328780373571]),
  (253296899,2,[2,1367,92647]),
  (1481895581,10,[2,2,5,11,131,51419]),
  (2329037,2,[2,2,103,5653]),
  (49599171953,3,[2,2,2,2,11,11,11,2329037]),
  (528330379643357,2,[2,2,2663,49599171953]),
  (276052888052034540814577945522621137,5,[2,2,2,2,3,29,253296899,1481895581,528330379643357])
]

set_option maxHeartbeats 0 in
private def gaps_13 : List (ℕ × ℕ × List ℕ) := [
  (229,100000000000000053287870990303533,[1373,1427,1471,1487,1559,1597,1621,1741,1753,1759,1783,1811,1861,1879,2003,2053,2203,2207,2339,2357,2543,2557,2647,2671,2843,2861,3011,3067,3187,3331,3361,3373,3821,3877,3917,4027,4271,4339,4583,4861,5077,5531,6029,6311,6397,6637,7103,7561,7573,8209,8543,10079,10771,11789,12853,12941,14897,15121,18049,18223,18287,19073,19801,20149,22343,23497,23741,25411,28627,34919,36373,37307,44879,47309,51361,52999,57791,59419,61151,70949,90617,91099,94583,96581,98251,103007,113287,133303,143443,147263,151477,154303,177763,197257,206917,249233,270271,305131,308327,310433,356549,412127,627479,783323,1150249,1152071,1172179,1256711,1290299,1538773,1831493,1939541,2013541,2025917,2058409,2512459,2767231,3053951,3920509,4326937,4334329,4423411,5466311,6483931,8445769,10229897,12245143,14721607,27936187,30599839,74736643]),
  (230,100000000000000298992030272550421,[1277,1399,1709,1721,1789,1879,1907,2081,2131,2293,2309,2657,2729,2731,2909,3023,3461,3739,4423,4447,4567,4817,4861,4973,5323,5519,5867,6029,6361,6473,7307,7349,9157,9677,10987,11239,11279,13613,14731,14813,16651,17327,18803,20029,21961,22067,22109,23099,25639,26029,28499,28547,30203,32587,35171,35543,36637,45737,50707,54493,63659,66877,70429,71671,79333,80779,82207,84869,88261,91781,105863,113359,130579,139387,149159,150503,153719,155069,155473,165877,189043,248839,265703,328777,348001,355783,429109,472643,539167,578213,747421,954157,989951,1466653,1693577,1887019,1968079,2185523,2291917,2403301,2559101,2636449,2697193,2860757,2920837,2994097,3390977,8542537,10043701,21607063,40006387,47011933,258995909,427058881,478874519,507882601]),
  (231,85982514713000000011868153512411,[1259,1319,1451,1471,1487,1523,1613,1709,1721,1811,1949,1979,2027,2213,2269,2311,2389,2539,2677,2749,2819,2887,3221,3313,3373,3529,3547,3581,3767,4021,4157,4297,4561,4597,4651,5023,5147,5309,5417,5581,5653,5741,5783,6547,6899,6947,7237,7351,7643,7823,9491,9677,10181,12007,13693,13763,14827,14897,15227,15241,19577,20399,21383,25243,25703,26711,27457,29201,32687,33589,35977,38447,39581,40361,44201,45779,46309,46679,58741,65633,71473,81689,82657,83921,86441,92863,113123,124363,181711,231677,232417,252829,278827,311869,352301,447683,566999,572461,620569,782473,1140973,1478863,1508489,1889219,2185033,2393327,2426761,2843677,3594583,6530177,7335701,10329751,12995137,13583069,25925773,43205681,121361431,257306263,347781673,359020481]),
  (232,8412123494621418000037703244464647009,[1259,1279,1301,1303,1307,1409,1423,1451,1627,1741,1747,1783,1787,1831,1861,2027,2207,2213,2447,2861,2897,2903,3049,3203,3407,3469,3709,3881,3989,4211,4481,5081,6343,6733,6793,7039,8011,8513,8677,8693,8971,9281,9391,9547,10151,10357,10463,10723,11353,11503,11923,12157,13411,13457,14831,14891,15139,15313,16249,16889,16987,17387,19157,19289,19387,19991,20219,20261,23893,26209,30803,32467,32843,34739,34847,35099,36683,40387,40577,41179,46687,48673,55721,74311,77647,81929,86353,86923,92707,103171,105509,109121,114661,119563,130769,140381,143401,179999,185533,227497,242863,267353,274973,276847,312943,317411,329677,360233,371311,374447,442151,481417,489043,526637,634807,727823,982981,1063661,1313371,1616983,2022791,2283709,2428891,2737961,2741183,2901649,3460139,5007539,5355419,8253079,8775647,19497547,19578617,20885849,22405069,25794701,29751881,30530543,43876907,193183973,3483349253]),
  (233,8412123494621418000037816523162422361,[1321,1373,1409,1499,1531,1543,1699,1753,1931,1933,2083,2141,2179,2237,2243,2441,2633,2789,2819,3313,3433,3701,4019,4157,4217,5059,5227,5483,7069,7213,8111,8117,9437,10091,10247,10799,11197,11933,12799,14851,16333,16729,18041,18097,18251,27779,29101,32203,33037,36721,38569,56501,59441,63559,64279,64871,66109,75781,84347,90731,112603,112759,121259,125789,125921,148817,150907,155383,167261,175393,251297,257921,284707,284741,327493,391693,393581,399227,421273,442699,446309,516437,556483,733111,812101,961871,1101917,1146877,1172803,1300153,1332671,1662319,1911253,2681611,2939291,2982149,4174271,4947871,6216191,6661873,8687953,9279313,9868459,11412229,12452621,14307383,20071409,30557081,33764849,39773369,52859809,55172129,77522981,95361017,170581007]),
  (234,41437872381314257606197887444158151,[1277,1301,1373,1481,1559,1607,1709,1723,1777,1993,2053,2579,2621,2633,2647,2707,2789,3137,3217,3229,3361,3407,3463,3541,3571,3797,3931,4057,4363,4441,4729,5119,5507,5639,5743,5869,6299,6983,7321,7351,7489,7499,7591,7993,8161,8219,8693,9619,10357,12437,13441,14419,14519,14969,16073,18311,20717,21529,23417,23629,24677,26713,26981,33679,40459,41183,41357,41981,45707,48751,49031,62233,70327,70571,70621,73331,76481,80803,89237,99251,129289,132241,132361,133321,176651,228731,242201,274423,426763,459257,474787,519433,688531,692821,746167,754417,980117,1034123,1110349,1421801,1456517,1668361,1747313,1767187,2058013,2075779,2097917,3103273,3755053,4017649,5705969,6727789,7914131,8116127,8578907,10084847,11781593,12093581,33823331,46638421,55142447]),
  (235,7456010135224214288027004617105699023,[1259,1279,1289,1291,1433,1447,1481,1489,1523,1531,1571,1597,1697,1783,1801,1867,1907,2153,2339,2347,2521,2531,2663,2707,2711,2741,2777,2887,3217,3539,3739,4177,4783,4831,5309,6037,6257,6473,6689,6719,6841,6911,8609,10141,10567,10993,12451,12923,13099,13151,14177,15443,15461,16333,17761,18749,18793,19759,20441,22501,22613,22751,22921,23857,24749,27109,28229,33479,44819,55691,83561,92347,95233,109303,115211,118891,123401,141371,166871,195931,201413,285161,326479,390739,395309,471451,506929,569269,664211,673979,699059,750037,865871,879199,1042849,1068233,1148977,1272881,1539569,1552567,1607981,1760261,1777043,1926647,1999871,2350753,2414117,3414577,3617641,4324127,7626539,7629529,9168409,10290209,22233257,36539753,37382599,38393843,126581681,200848547,585616481]),
  (236,276052888052034540814577945522618777,[1279,1283,1307,1319,1433,1471,1481,1483,1523,1553,1669,1697,1747,1753,1759,1949,1973,1999,2029,2113,2153,2293,2389,2411,2503,2557,2633,2819,2851,2861,3061,3119,3191,3257,3371,3463,3499,3673,3803,3917,4051,4091,4093,4657,4679,5059,5231,5273,5387,5779,6163,7219,7573,8269,10091,10687,11807,12841,13229,14107,15083,15923,16477,16729,16787,19763,28051,29191,29761,29863,31357,31663,33851,34211,39461,57923,63493,63857,72883,75377,89057,118913,144883,153059,191453,275911,294731,297467,386489,407383,442721,459113,598789,630593,768799,770863,941179,1833131,2063293,2896813,4892359,5975659,7036207,7317619,9120277,9344891,22485263,24556783,25369301,26067673,34190957,2136947269])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_13_ok : checkChunk 229 236 certs_13 gaps_13 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_14 : List (ℕ × ℕ × List ℕ) := [
  (4818674407,7,[2,3,7,7,13,251,5023]),
  (173472278653,2,[2,2,3,3,4818674407]),
  (1152202874813227,2,[2,3,3,3,3,41,173472278653]),
  (69132172488793621,6,[2,2,3,5,1152202874813227]),
  (441616317858413650949,2,[2,2,1597,69132172488793621]),
  (372702466684388169491905753606863209,3,[2,2,2,5479,86579,222389,441616317858413650949]),
  (352481809,19,[2,2,2,2,3,7,17,23,2683]),
  (3841559,13,[2,7,17,16141]),
  (353423429,3,[2,2,23,3841559]),
  (21998411103733681,26,[2,2,2,2,3,5,7,7,11,11,47,3779,87041]),
  (186351233342194084745952876803432789,2,[2,2,17,352481809,353423429,21998411103733681]),
  (372702466684388169491905753606865579,2,[2,186351233342194084745952876803432789]),
  (1226801,3,[2,2,2,2,5,5,3067]),
  (1531027,2,[2,3,3,7,29,419]),
  (4116311,11,[2,5,11,23,1627]),
  (971449397,3,[2,2,59,4116311]),
  (1327590517535377,10,[2,2,2,2,3,71,401,971449397]),
  (31307166451381794253039197823141856017,10,[2,2,2,2,3,3,3,149,195053,1226801,1531027,1327590517535377]),
  (16146211,3,[2,3,5,41,13127]),
  (2775277,6,[2,2,3,3,3,7,3671]),
  (11101109,2,[2,2,2775277]),
  (8300671892446963889551,3,[2,3,5,5,23,577,3343,112361,11101109]),
  (31307166451381794253039197823141858397,2,[2,2,59,211,4691,16146211,8300671892446963889551]),
  (128166695689,22,[2,2,2,3,41,71,701,2617]),
  (512666782757,2,[2,2,128166695689]),
  (142184417,5,[2,2,2,2,2,11,403933]),
  (2249090208625832591,13,[2,5,11971,132137,142184417]),
  (6432010186624466331038087741770304033,3,[2,2,2,2,2,47,3709,512666782757,2249090208625832591]),
  (40884709,2,[2,2,3,23,41,3613]),
  (5805628679,7,[2,71,40884709]),
  (11248961,3,[2,2,2,2,2,2,5,35153]),
  (23725601,3,[2,2,2,2,2,5,5,47,631]),
  (2668883603505611,2,[2,5,11248961,23725601]),
  (83854988380344544814501,2,[2,2,5,5,5,7,47,191,2668883603505611]),
  (167709976760689089629003,2,[2,83854988380344544814501]),
  (6432010186624466331038087741770306423,3,[2,3,3,367,5805628679,167709976760689089629003]),
  (954206972377,10,[2,2,2,3,7,47,6427,18803]),
  (133795271,11,[2,5,7,17,29,3877]),
  (19691987985781,13,[2,2,3,5,11,223,133795271]),
  (100000000000000260577573511370419,2,[2,13,79,2591,954206972377,19691987985781]),
  (16520353,7,[2,2,2,2,2,3,37,4651]),
  (165203531,2,[2,5,16520353]),
  (1591563503,5,[2,41,881,22031]),
  (62760331,7,[2,3,3,5,23,30319]),
  (3117431161433,5,[2,2,2,7,887,62760331]),
  (100000000000000260577573511372819,2,[2,61,165203531,1591563503,3117431161433]),
  (363877609009,11,[2,2,2,2,3,577,1571,8363]),
  (1502027810893,5,[2,2,3,3,7,12347,482743]),
  (13587343577338079,19,[2,4523,1502027810893]),
  (6432010186624466331037890175626823123,5,[2,3,7,17,17,19,5641,363877609009,13587343577338079]),
  (26487544691,6,[2,5,29,179,617,827]),
  (1630843,5,[2,3,271807]),
  (309860171,2,[2,5,19,1630843]),
  (11641998175574381,2,[2,2,5,71,26459,309860171]),
  (4400675310367116019,3,[2,3,3,3,7,11641998175574381]),
  (6432010186624466331037890175626825533,2,[2,2,269,51283,26487544691,4400675310367116019]),
  (533204849,3,[2,2,2,2,11,47,73,883]),
  (287930618461,2,[2,2,3,3,3,5,533204849]),
  (1200840327702767221201,23,[2,2,2,2,3,3,5,5,67,17291,287930618461]),
  (2144700825277142257064987,2,[2,19,47,1200840327702767221201]),
  (33049839717520762181371449671,7,[2,5,23,67,2144700825277142257064987]),
  (4162693412101175038268096828961793,7,[2,2,2,2,2,2,2,2,2,2,3,41,33049839717520762181371449671]),
  (13653634391691854125519357598994681041,3,[2,2,2,2,5,41,4162693412101175038268096828961793]),
  (27307268783383708251038715197989362083,2,[2,13653634391691854125519357598994681041]),
  (8316853,2,[2,2,3,29,23899]),
  (380468945413,2,[2,2,3,3,1009,1399,7487]),
  (2374517,2,[2,2,593629]),
  (398918857,10,[2,2,2,3,7,2374517]),
  (95740525681,14,[2,2,2,2,3,5,398918857]),
  (874876923672979,2,[2,3,1523,95740525681]),
  (547227594848350056025572717589,2,[2,2,3,137,380468945413,874876923672979]),
  (27307268783383708251038715197989364503,3,[2,3,8316853,547227594848350056025572717589]),
  (4662401,3,[2,2,2,2,2,2,2,5,5,31,47]),
  (77728945381,6,[2,2,3,5,127,1327,7687]),
  (36631192303317663637,2,[2,2,3,13,17,83,2141,77728945381]),
  (74805716740267093277359847407,3,[2,3,73,4662401,36631192303317663637]),
  (72692156019487586823901322278362623,5,[2,97,5009,74805716740267093277359847407]),
  (2713313,3,[2,2,2,2,2,7,12113]),
  (5426627,2,[2,2713313]),
  (2876112311,7,[2,5,53,5426627]),
  (1396327,3,[2,3,409,569]),
  (5585309,2,[2,2,1396327]),
  (2979918740153,3,[2,2,2,17,3923,5585309]),
  (34869494399886211883530671331,2,[2,3,5,135617,2876112311,2979918740153]),
  (72692156019487586823901322278365053,2,[2,2,521173,34869494399886211883530671331])
]

set_option maxHeartbeats 0 in
private def gaps_14 : List (ℕ × ℕ × List ℕ) := [
  (237,372702466684388169491905753606863209,[1289,1297,1301,1361,1543,1553,1699,1721,1733,1759,1979,1993,2069,2347,2351,2441,2467,2543,2753,2939,3163,3313,3389,3449,3631,3643,3769,4229,4789,5303,6221,6323,6473,6701,7243,7823,7841,9421,9923,10039,10141,11369,13217,14173,14423,16427,17957,20887,21401,23813,27943,36131,36467,41513,48673,49369,52757,54721,60413,66931,68729,69263,77383,80681,102013,118033,152239,156677,193153,215801,254329,254873,342077,359311,463501,516977,1018217,1195907,1352167,1442627,1474843,1578169,1653763,1655377,2354083,2991883,4344323,6438361,8806081,14276347,14284001,17785499,18950647,19201621,21106213,27508487,32016373,48929483,398621569]),
  (238,31307166451381794253039197823141856017,[1259,1301,1307,1399,1483,1579,1607,1787,1867,1913,2017,2083,2393,2447,2539,2551,2593,2633,2713,3251,3467,3779,4261,4339,4391,4523,4801,5387,5519,5669,5927,6317,7069,7723,8329,8563,8641,8819,9173,9791,9857,10141,11329,11953,12619,12743,14389,15619,16453,19237,20341,22807,25867,27059,29303,32261,32803,33749,34537,35171,35569,39293,39709,40471,45263,45737,47161,53653,56041,63281,69203,71039,84827,94427,95789,96457,100769,101917,111871,112571,130051,136303,144163,162419,171653,178793,183259,234323,241739,310027,347401,413081,500057,617689,760939,822893,839381,923687,980489,1377133,1448611,1893823,1963457,2009977,2901029,4032901,5339603,5512691,6889859,7503833,8511383,9794891,10407493,21689959,26184113,27089401,106260587,127505437,220896791,455986331,2242906291]),
  (239,6432010186624466331038087741770304033,[1259,1327,1423,1511,1531,1567,1579,1619,1663,1667,1759,1787,2069,2087,2089,2281,2333,2339,2347,2467,2543,2767,2789,3191,3313,3373,3659,4201,4397,4621,4937,5653,5741,6353,6863,7477,7547,7573,7823,8461,8689,8861,9497,9613,9857,10169,10457,10853,11593,11699,12197,12637,13241,13903,14437,15277,15671,15889,16477,16493,16903,17183,17231,17239,18251,20483,21961,22259,29723,31751,35897,50461,58099,59167,61331,67219,69877,71593,78901,80239,91237,108109,122267,134947,152417,164419,171889,192103,205627,249439,253531,285731,312589,320237,372901,424169,437587,614297,903919,956273,997811,998117,1187639,1225657,1384337,1446083,1653731,1978037,2148989,4123303,4410019,4418977,7186987,7335019,7863689,9620993,9783811,18741637,28680749,58814603,100259077]),
  (240,100000000000000260577573511370419,[1279,1559,1567,1601,1607,1619,1811,2003,2153,2179,2213,2287,2351,2473,2713,3061,3119,3187,3391,3449,3559,3947,4093,4241,4253,4327,4673,5261,5807,5851,6007,6263,6301,6451,6521,7559,7691,7853,9283,10091,12097,12241,12611,14293,15971,18757,19001,21187,22153,22157,22699,25889,26833,28807,29917,30341,30631,36299,36319,41257,41521,42509,43651,66931,67537,70793,84121,87481,104173,130547,131437,132157,136033,140057,146213,146407,153113,155621,204143,226103,239933,280513,283163,287731,321221,479701,519539,766333,870049,900607,969679,985181,1013569,1020419,1087517,1281961,1294609,1680839,1734353,1796021,1966163,2233031,2862941,3254527,3897269,5086483,7089403,7170883,7649737,8824351,9715967,39760967,43899839,53045507,72685367,773930497]),
  (241,6432010186624466331037890175626823123,[1279,1291,1367,1609,1613,1871,1877,1879,1949,1993,2039,2113,2161,2179,2287,2347,2437,2549,2579,2621,2683,2699,2707,2791,2801,2897,3001,3163,3319,3373,3461,3541,3881,3989,4099,4157,4801,4967,5197,5237,5557,5669,6211,6637,6911,7639,10979,11329,11483,11699,11813,13159,13931,14177,15643,17383,18097,18311,19081,19447,19609,21383,24179,24917,27479,31063,31573,38609,41903,45557,47269,49109,64489,69403,88853,105019,125539,131627,143779,145477,147547,236461,251203,271553,283463,290791,316193,388057,432781,656839,663049,687413,1186807,1389749,1488749,1706141,1762771,2040149,2079257,2478661,2743007,2783107,3200177,3526513,3557987,4108453,4736803,5935427,6404141,6998447,7302319,9300637,9799967,9907621,12586633,16591301,16881647,17657287,18133891,24461669,28946303,29048893,98866429,187850671,192513199,274648687]),
  (242,27307268783383708251038715197989362083,[1283,1321,1327,1361,1471,1487,1543,1559,1609,1613,1619,1637,1721,1801,1847,2027,2069,2237,2243,2311,2347,2351,2393,2423,2467,2657,2699,2753,2819,2903,3001,3041,3061,3299,3307,3329,3677,3709,3917,4049,4201,4231,4397,4519,5323,5351,5519,6481,6793,6833,7039,7103,7589,8807,9239,9473,10133,10313,11071,11369,11491,11903,11971,13339,14173,19211,19289,19777,20123,20663,21143,22229,22783,23327,26993,27103,27361,30013,34259,45863,48073,51893,51991,52783,59497,60167,65293,66361,68483,70849,93283,103903,121063,138403,149381,149533,154733,155719,156943,167317,167911,175393,180473,186569,210857,224617,262109,325439,360193,377471,425813,439823,523487,615661,697351,740237,764993,1068887,1133633,1233599,1390331,2262541,3173089,3576673,4228177,4251157,5805377,6484433,6641351,8413289,12101407,12251269,13062199,13187477,14938841,17726213,30072197,41914507,44700839,93789389,134295127]),
  (243,72692156019487586823901322278362623,[1297,1423,1483,1511,1571,1619,1621,1709,1721,1733,1741,1747,1759,1783,1871,1879,1999,2053,2141,2143,2213,2251,2423,2707,2713,2801,2903,3061,3089,3167,3217,3329,3539,3541,3673,4129,4159,4733,5507,5689,5791,6131,6203,6703,7069,8663,9941,10079,10657,10729,12289,13441,14149,16139,16901,17027,17327,17393,19457,21001,21193,23311,25633,28309,32503,48533,57271,60493,63709,68699,73013,73727,75821,81629,99181,111497,113171,123289,134741,140351,146099,176321,188317,190979,238481,249859,282229,357569,449563,455717,565979,684559,703673,805031,975743,1201097,1321319,1469141,1763803,1871677,2416717,2444191,2595353,2836103,3187631,3216337,4448027,7889257,14749457,18604913,18724787,24978929,27540871,30762803,40994689,47409949,57662921,181598237,327004949,419006629])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_14_ok : checkChunk 237 243 certs_14 gaps_14 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def certs_15 : List (ℕ × ℕ × List ℕ) := [
  (3842603,2,[2,41,46861]),
  (50339458659237281,3,[2,2,2,2,2,5,13,1283,4909,3842603]),
  (509233963796844334597,2,[2,2,3,3,281,50339458659237281]),
  (70279324069311120253060515503233,7,[2,2,2,2,2,2,2,3,3,5009,23917,509233963796844334597]),
  (42535295865117307933000321919052715057,10,[2,2,2,2,3,3,3,3,467,70279324069311120253060515503233]),
  (2424792701,2,[2,2,5,5,11,61,36137]),
  (2813663,5,[2,43,32717]),
  (16881979,2,[2,3,2813663]),
  (18536412943,3,[2,3,3,61,16881979]),
  (711673401571364407927324352815097,3,[2,2,2,281,28669,245681,2424792701,18536412943]),
  (42535295865117307933000321919052717497,3,[2,2,2,31,241,711673401571364407927324352815097]),
  (5889857,3,[2,2,2,2,2,2,7,13147]),
  (477655622987,2,[2,23,41,43,5889857]),
  (133458671,11,[2,5,17,43,18257]),
  (1279868654891,2,[2,5,7,137,133458671]),
  (67499859160952759182934453284757411,2,[2,5,7,7,331,680767,477655622987,1279868654891]),
  (88051637153,3,[2,2,2,2,2,31,2153,41227]),
  (33925538550971384201,14,[2,2,2,5,5,13,17,23,379,88051637153]),
  (213754301492719890721398691,2,[2,3,5,11,61,313,33925538550971384201]),
  (67499859160952759182934453284759861,2,[2,2,3,3,5,7,7,35803,213754301492719890721398691]),
  (2101907,2,[2,41,25633]),
  (111787639,6,[2,3,3727,4999]),
  (168410201,19,[2,2,2,5,5,7,120293]),
  (1347281609,3,[2,2,2,168410201]),
  (2694563219,2,[2,1347281609]),
  (31224598581773,2,[2,2,2897,2694563219]),
  (100000000000000198406213134042271,23,[2,5,29,47,2101907,111787639,31224598581773]),
  (4817467,2,[2,3,3,267637]),
  (6962014039,3,[2,3,7,31,1801,2969]),
  (392406959294197,18,[2,2,3,7,11,61,6962014039]),
  (9144403778193692955497,3,[2,2,2,11,264811,392406959294197]),
  (100000000000000198406213134044731,2,[2,5,227,4817467,9144403778193692955497]),
  (60964531,3,[2,3,5,11,37,4993]),
  (324703066630039,3,[2,3,67,13249,60964531]),
  (17337000068398191082523,2,[2,41,651139,324703066630039]),
  (87045037545019379552454697820633,3,[2,2,2,29,389,55633,17337000068398191082523]),
  (800321148231448212078039011631971893423,3,[2,3,29,53,997,87045037545019379552454697820633]),
  (68234167,6,[2,3,3,7,7,11,13,541]),
  (272936669,2,[2,2,68234167]),
  (17135737,7,[2,2,2,3,23,37,839]),
  (788243903,5,[2,23,17135737]),
  (1204561,29,[2,2,2,2,3,3,5,7,239]),
  (2653127512649,3,[2,2,2,275321,1204561]),
  (3852341148366349,2,[2,2,3,11,11,2653127512649]),
  (800321148231448212078039011631971895893,2,[2,2,73,3307,272936669,788243903,3852341148366349]),
  (2149349,2,[2,2,127,4231]),
  (2758921695854243,5,[2,23,2357,11839,2149349]),
  (1382501,2,[2,2,5,5,5,5,7,79]),
  (127190093,2,[2,2,23,1382501]),
  (3815702791,3,[2,3,5,127190093]),
  (198416545133,2,[2,2,13,3815702791]),
  (460723217798827,2,[2,3,3,3,43,198416545133]),
  (1286251686682943206871,17,[2,5,7,39883,460723217798827]),
  (6934096655940312638376831709094450537963,2,[2,977,2758921695854243,1286251686682943206871]),
  (2605259,2,[2,157,8297]),
  (5210519,13,[2,2605259]),
  (10421039,13,[2,5210519]),
  (1375452095533,2,[2,2,3,17,647,10421039]),
  (1634796409,23,[2,2,2,3,7,7,31,44843]),
  (1549786995733,2,[2,2,3,79,1634796409]),
  (27107605915003,2,[2,3,3,683,14957,147419]),
  (271076059150031,7,[2,5,27107605915003]),
  (542152118300063,5,[2,271076059150031]),
  (6934096655940312638376831709094450540443,2,[2,3,1375452095533,1549786995733,542152118300063]),
  (1413481,7,[2,2,2,3,5,11779]),
  (237464809,11,[2,2,2,3,7,1413481]),
  (198500776499,2,[2,29,239,1733,8263]),
  (681468643,3,[2,3,3,631,59999]),
  (2231128337183,5,[2,1637,681468643]),
  (262648228503590002090516853342150727107,2,[2,17,73453,237464809,198500776499,2231128337183]),
  (1541471,14,[2,5,7,19,19,61]),
  (536610097,5,[2,2,2,2,3,3,3,3,3,11,12547]),
  (16098302911,6,[2,3,5,536610097]),
  (257572846577,3,[2,2,2,2,16098302911]),
  (1556189,2,[2,2,389047]),
  (1292019530678355403,2,[2,3,3,7,11,19,31,31,53,619,1556189]),
  (42597010988787658361804544707969,3,[2,2,2,2,2,2,2,257572846577,1292019530678355403]),
  (262648228503590002090516853342150729597,2,[2,2,1541471,42597010988787658361804544707969]),
  (1090031,13,[2,5,19,5737]),
  (6378731,2,[2,5,637873]),
  (21815327,5,[2,13,839051]),
  (3885440630663,5,[2,19,43,109,21815327]),
  (788326121815785006036180708580338289,13,[2,2,2,2,3,7,223,389447,1090031,6378731,3885440630663]),
  (1942319,7,[2,7,17,8161]),
  (1070473772111,7,[2,5,312413,342647]),
  (83461897,5,[2,2,2,3,3,7,7,41,577]),
  (94787121902056333,11,[2,2,3,7,23,587833,83461897]),
  (788326121815785006036180708580340789,2,[2,2,1942319,1070473772111,94787121902056333])
]

set_option maxHeartbeats 0 in
private def gaps_15 : List (ℕ × ℕ × List ℕ) := [
  (244,42535295865117307933000321919052715057,[1291,1301,1303,1321,1433,1493,1523,1583,1597,1621,1669,1709,1733,1753,1787,1933,2017,2161,2243,2459,2549,2557,2621,2647,2687,2707,2797,3049,3061,3323,3533,3643,4027,4463,4651,4679,4733,4801,4993,4999,5393,5521,5641,5851,5879,6833,7109,7177,7499,8861,9181,10973,11719,12583,12829,13109,13441,13859,14251,14341,14449,15787,16183,16253,17387,17579,18077,18329,18379,19183,19543,19697,19753,22783,23417,23899,24203,25303,28439,31573,34471,36943,37321,37483,41759,46819,52609,74311,89443,90023,90379,101957,117937,123449,134227,151597,165719,196561,229127,241537,255473,260179,293621,381943,409237,431611,581953,815713,911861,1224851,1266719,1299029,2226197,2380003,4364909,4386637,4876783,5182897,5494091,6665537,6802027,7016609,10266629,11683697,12277241,12906527,15264533,21906809,68680627,73628521]),
  (245,67499859160952759182934453284757411,[1283,1291,1367,1373,1409,1459,1499,1627,1669,1697,1733,1787,2039,2069,2087,2161,2213,2237,2309,2477,2503,2549,2683,2731,3167,3527,3571,3779,3863,3917,4523,4691,4733,5039,5189,5209,5521,5581,5647,5843,6197,6469,6619,6907,7127,7193,8431,8761,8803,8933,9473,9601,10771,11519,11863,12413,12823,13331,14683,14831,14851,15263,15733,17387,20771,21529,22039,22123,22691,23327,26717,27583,28057,29423,30577,31307,34403,35267,35291,36479,42841,52121,54497,54983,64579,69119,72893,85453,89069,94559,103099,112919,114781,131617,169523,172759,175211,192029,210209,219607,305021,314543,320953,482711,598691,607909,754399,875543,949021,962119,962441,981961,1113491,1746263,2023171,2595097,2740999,2939207,3042857,3551489,4727687,5236579,6687773,7241183,7509241,7894723,10819163,12108737,16533169,19882427,28529623,50890327,78646433]),
  (246,100000000000000198406213134042271,[1321,1367,1531,1667,1801,1861,1871,1877,1951,1993,2003,2311,2591,2693,2819,2953,3167,3203,3361,3469,3701,3943,4397,4451,4523,4621,4649,4703,4871,4909,4937,5381,5399,5417,5569,5581,5639,6689,6949,7393,7687,8147,8353,8419,8543,8563,9127,10211,10601,11329,11959,12037,12269,12823,13259,13381,13859,15083,15313,15319,16223,16931,24919,25171,27581,28019,34297,40289,40487,46261,47491,47563,49037,52391,53699,54013,54311,55163,57923,73607,90749,109843,125591,154943,172169,175727,216263,254197,262741,270913,287321,299681,311827,316859,337039,399149,451831,469193,480517,500483,654541,686687,688097,710951,772391,961313,1083449,1494037,1755707,1894163,2347421,2389967,2409859,3602021,3779929,4821241,5311703,6771487,7630577,9346301,11460523,11527249,20151407,20856007,21031079,24243743,28765049,30744737,33678523,38299727,70870907]),
  (247,800321148231448212078039011631971893423,[1307,1319,1429,1451,1511,1613,1619,1627,1657,1693,1697,1801,1811,1823,1831,1993,2221,2239,2273,2539,2591,2617,2689,2719,2909,2969,3209,3557,3583,4139,4211,4813,5653,6481,7027,7309,7529,7577,8431,8623,8731,9127,9857,10103,10247,10853,11317,11489,11789,13163,13259,13697,14549,15227,15427,17099,18089,27647,28661,29753,29851,30697,34981,36761,43457,43607,44839,51283,52691,60631,61927,69401,70729,76579,86249,92153,126067,128693,145267,155657,173923,182423,184463,185767,248861,280187,287437,290701,302551,454483,529579,582601,612713,748817,942583,1555633,1648237,1820747,2287937,2454889,3289241,3675131,3723227,4428913,5260873,5750399,7499753,7507333,46714919,47320883,49670941,52196981,83694937,200387923,226399031]),
  (248,6934096655940312638376831709094450537963,[1283,1301,1307,1373,1481,1487,1571,1873,1933,2203,2273,2341,2383,2423,2473,2593,2671,2719,2851,2909,3067,3109,3181,3617,3851,4409,4597,5987,6113,6173,6619,6737,7333,7607,7621,9479,10891,11059,12527,18233,18713,19051,19483,22063,22567,22643,23747,25057,27179,27617,32083,33053,37783,39209,40037,43321,46573,56519,63647,70199,71293,72649,95231,144773,173039,177539,208001,210209,216649,217069,229847,231631,283277,343253,387727,399059,515597,548347,626623,639703,859121,970133,995539,1056073,1146823,1286581,1501177,1523099,1535717,2014549,2572153,3251447,4167341,5387177,10620439,12277061,12779687,13423967,18454837,21925567,35361083,41927267,51118481,82924123,181049509]),
  (249,262648228503590002090516853342150727107,[1291,1447,1453,1487,1489,1523,1579,1657,1723,1741,1783,1907,1993,2053,2099,2333,2341,2789,3061,3329,3407,3517,3557,3697,5167,5717,6263,6323,6689,6803,6899,7297,7757,8101,8273,9491,9521,9887,10891,10973,11251,11497,12097,12347,14423,14639,15331,15451,17551,18287,19507,19861,23473,23873,25667,29641,33767,37511,38651,44273,46133,47129,50177,50599,54881,58967,62753,94111,96331,101149,105211,116791,136193,136337,146291,158663,171043,177791,179693,185819,207491,218521,230551,329123,334651,351079,360089,414737,429397,444109,462827,538931,668111,762577,797947,870811,1217561,1601023,1793941,1851463,2038313,2045761,2678101,3310721,3846653,4676767,5685523,6450133,6545713,8610659,13235389,14364307,14529299,18618191,26517839,38676493,305470351]),
  (250,788326121815785006036180708580338289,[1291,1409,1427,1453,1489,1531,1543,1559,1621,1657,1693,1709,1777,2411,2467,2477,2659,2693,2713,2719,2731,2749,2851,2939,3041,3049,3163,3299,3323,3491,3529,3557,3673,3719,3877,4049,4217,4903,5261,5807,5849,6073,6869,7079,7109,7507,7517,7621,8513,8669,8839,9157,9203,9349,9479,9781,9787,10613,11587,12541,12763,13337,13751,14303,17981,19139,19289,19309,20029,20269,30661,31153,34123,34213,35027,36373,40499,41113,44647,45053,45949,47591,47713,56501,61819,67433,82609,83939,107671,113143,120889,135193,141179,143527,182041,186253,188011,221873,241679,251917,253607,265813,323717,503611,658309,721397,726307,793517,891439,905999,930211,1045801,1060019,1096097,1154737,1170709,1186411,1322117,1332949,1382309,1746581,1880327,2242217,2324419,2837803,2963479,3172439,4197821,5056151,5087809,6190367,7542763,9628063,11801567,14638289,15538321,19282633,19542071,19663529,20691667,21223261,26406059,35632897,38219717,171327601,193350211])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_15_ok : checkChunk 244 250 certs_15 gaps_15 = true := by decide +kernel

theorem step_proof : OMA.R_oeis_a392116_R1_H1_R1_H2_R1.H1 := by
  intro k hlow hhigh
  by_cases h0 : k ≤ 50
  · exact checkChunk_range 19 50 certs_0 gaps_0 chunk_0_ok k (by omega) h0
  by_cases h1 : k ≤ 78
  · exact checkChunk_range 51 78 certs_1 gaps_1 chunk_1_ok k (by omega) h1
  by_cases h2 : k ≤ 102
  · exact checkChunk_range 79 102 certs_2 gaps_2 chunk_2_ok k (by omega) h2
  by_cases h3 : k ≤ 123
  · exact checkChunk_range 103 123 certs_3 gaps_3 chunk_3_ok k (by omega) h3
  by_cases h4 : k ≤ 141
  · exact checkChunk_range 124 141 certs_4 gaps_4 chunk_4_ok k (by omega) h4
  by_cases h5 : k ≤ 158
  · exact checkChunk_range 142 158 certs_5 gaps_5 chunk_5_ok k (by omega) h5
  by_cases h6 : k ≤ 171
  · exact checkChunk_range 159 171 certs_6 gaps_6 chunk_6_ok k (by omega) h6
  by_cases h7 : k ≤ 183
  · exact checkChunk_range 172 183 certs_7 gaps_7 chunk_7_ok k (by omega) h7
  by_cases h8 : k ≤ 193
  · exact checkChunk_range 184 193 certs_8 gaps_8 chunk_8_ok k (by omega) h8
  by_cases h9 : k ≤ 203
  · exact checkChunk_range 194 203 certs_9 gaps_9 chunk_9_ok k (by omega) h9
  by_cases h10 : k ≤ 212
  · exact checkChunk_range 204 212 certs_10 gaps_10 chunk_10_ok k (by omega) h10
  by_cases h11 : k ≤ 220
  · exact checkChunk_range 213 220 certs_11 gaps_11 chunk_11_ok k (by omega) h11
  by_cases h12 : k ≤ 228
  · exact checkChunk_range 221 228 certs_12 gaps_12 chunk_12_ok k (by omega) h12
  by_cases h13 : k ≤ 236
  · exact checkChunk_range 229 236 certs_13 gaps_13 chunk_13_ok k (by omega) h13
  by_cases h14 : k ≤ 243
  · exact checkChunk_range 237 243 certs_14 gaps_14 chunk_14_ok k (by omega) h14
  exact checkChunk_range 244 250 certs_15 gaps_15 chunk_15_ok k (by omega) hhigh

end OMA.P_oeis_a392116_19_250

theorem OMA.solution : OMA.R_oeis_a392116_R1_H1_R1_H2_R1.H1 :=
  OMA.P_oeis_a392116_19_250.step_proof
