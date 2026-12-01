import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1

/-!
# Proof of Zhang's Lemma 9 for finite solvable ah-groups

In a finite solvable group `G` whose conjugacy classes have pairwise distinct sizes,
no element `x` can have centralizer of order `3 ^ (k + 1) * 5`.
-/

-- Step ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H3.R1.H3: hypothesis H3 of reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H3.R1
-- Credit: @grass-bit
-- H3 := ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G],     ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →     ∀ (x : G) (k : ℕ), Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 3 ^ (k + 1) * 5

namespace OMA.SolvableAhLemma9

open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

/-- If `C_G(x)` has odd order divisible by an odd prime `p`, then `p` must divide `orderOf x`.
Otherwise an element `y ∈ C_G(x)` of order `p` is inverted inside `C_G(x)` by local
anti-homogeneity, contradicting oddness of `|C_G(x)|`. -/
private lemma prime_dvd_orderOf_of_odd_centralizer {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x : G}
    (hodd : Odd (Nat.card (Subgroup.centralizer ({x} : Set G))))
    {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hpdvd : p ∣ Nat.card (Subgroup.centralizer ({x} : Set G))) :
    p ∣ orderOf x := by
  classical
  by_contra hndvd
  let C := Subgroup.centralizer ({x} : Set G)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := C) p hpdvd
  have hyG : orderOf (y : G) = p := (Subgroup.orderOf_coe y).trans hy
  have hyinvG : orderOf ((y : G)⁻¹) = p := (orderOf_inv (y : G)).trans hyG
  have hco : (orderOf x).Coprime (orderOf (y : G)) := by
    rw [hyG]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hcoinv : (orderOf x).Coprime (orderOf ((y : G)⁻¹)) := by
    rw [hyinvG]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hxy : Commute x (y : G) := (Subgroup.mem_centralizer_singleton_iff.mp y.2).symm
  have hxyinv : Commute x ((y : G)⁻¹) := hxy.inv_right
  have hcent : Subgroup.centralizer ({(y : G)} : Set G) = Subgroup.centralizer {((y : G)⁻¹)} :=
    centralizer_singleton_eq_of_zpowers_eq Subgroup.zpowers_inv.symm
  obtain ⟨c, hcx, hcy⟩ := exists_conj_of_card_centralizer_inf_eq h hxy hxyinv hco hcoinv
    (by rw [hcent])
  have hcC : c ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hcx
  have hcord : orderOf c ∣ Nat.card C := by
    rw [← Subgroup.orderOf_mk c hcC]
    exact orderOf_dvd_natCard (⟨c, hcC⟩ : C)
  have hy1 : (y : G) = 1 :=
    eq_one_of_odd_of_conj_eq_inv (hodd.of_dvd_nat hcord) (hyG ▸ hpodd) hcy
  rw [hy1, orderOf_one] at hyG
  exact hp.ne_one hyG.symm

/-- Iterated conjugation when `g * y * g⁻¹ = y ^ 2`. -/
private lemma pow_conj_sq {G : Type*} [Group G] {g y : G} (hg : g * y * g⁻¹ = y ^ 2) :
    ∀ n : ℕ, g ^ n * y * (g ^ n)⁻¹ = y ^ (2 ^ n)
  | 0 => by simp
  | n + 1 => by
      have ih := pow_conj_sq hg n
      calc g ^ (n + 1) * y * (g ^ (n + 1))⁻¹
          = g * (g ^ n * y * (g ^ n)⁻¹) * g⁻¹ := by rw [pow_succ']; group
        _ = g * (y ^ (2 ^ n)) * g⁻¹ := by rw [ih]
        _ = (g * y * g⁻¹) ^ (2 ^ n) := conj_pow.symm
        _ = (y ^ 2) ^ (2 ^ n) := by rw [hg]
        _ = y ^ (2 ^ (n + 1)) := by rw [← pow_mul, ← pow_succ']

/-- If `y ^ 5 = 1`, then `y ^ (16 ^ q) = y` for every `q : ℕ`. -/
private lemma pow_sixteen_pow_eq_self {G : Type*} [Group G] {y : G} (hy5 : y ^ 5 = 1) :
    ∀ q : ℕ, y ^ (16 ^ q) = y
  | 0 => by simp
  | q + 1 => by
      have ih := pow_sixteen_pow_eq_self hy5 q
      calc y ^ (16 ^ (q + 1))
          = (y ^ (16 ^ q)) ^ 16 := by rw [pow_succ, pow_mul]
        _ = y ^ 16 := by rw [ih]
        _ = (y ^ 5) ^ 3 * y := by rw [← pow_mul, ← pow_succ]
        _ = y := by rw [hy5, one_pow, one_mul]

/-- If `t` inverts `s` in `H` and `s ^ 2` conjugates `z` to `z ^ 4`, then any image of `z` inside
a normal cyclic subgroup of a quotient of `H` has order dividing `3`. -/
private lemma orderOf_image_dvd_three_local {H Q : Type*} [Group H] [Group Q]
    (f : H →* Q) (B : Subgroup Q) [B.Normal] [IsCyclic B]
    {s t z : H} (hts : t * s * t⁻¹ = s⁻¹) (hsz : s ^ 2 * z * (s ^ 2)⁻¹ = z ^ 4)
    (hzB : f z ∈ B) : orderOf (f z) ∣ 3 := by
  let u : B := ⟨f z, hzB⟩
  let act : H →* MulAut B := MulAut.conjNormal.comp f
  let e := IsCyclic.mulAutMulEquiv B
  let φ := e.toMonoidHom.comp act
  have hr : φ s = (φ s)⁻¹ := by
    simpa [mul_comm] using congrArg φ hts
  have ha : act (s ^ 2) = 1 := by
    apply e.injective
    change e (act (s ^ 2)) = e 1
    rw [map_one]
    change φ (s ^ 2) = 1
    rw [pow_two, map_mul]
    nth_rw 2 [hr]
    exact mul_inv_cancel _
  have hsu : act (s ^ 2) u = u ^ 4 := by
    apply Subtype.ext
    change f (s ^ 2) * f z * (f (s ^ 2))⁻¹ = (f z) ^ 4
    simpa using congrArg f hsz
  have h4 : u ^ 4 = u := by
    calc u ^ 4 = act (s ^ 2) u := hsu.symm
      _ = u := by rw [ha]; rfl
  have h3 : u ^ 3 = 1 := by
    have he : u ^ 3 * u = 1 * u := by
      simpa only [← pow_succ, one_mul] using h4
    exact mul_right_cancel he
  exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h3)

/-- In a finite solvable group `H` with `¬ 5 ^ 2 ∣ |H|`, no element `z` of order `5` can satisfy
`s ^ 2 * z * (s ^ 2)⁻¹ = z ^ 4` for an element `s` inverted in `H`. -/
private lemma false_of_solvable_not_sq_dvd_five {H : Type*} [Group H] [Fintype H]
    [Group.IsSolvable H] (hsq : ¬ 5 ^ 2 ∣ Nat.card H)
    {s t z : H} (hz : orderOf z = 5)
    (hts : t * s * t⁻¹ = s⁻¹) (hsz : s ^ 2 * z * (s ^ 2)⁻¹ = z ^ 4) : False := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hz1 : z ≠ 1 := fun hh => Nat.prime_five.ne_one (by simpa only [hh, orderOf_one] using hz.symm)
  apply not_isSolvable_of_mem_derivedSeries hz1 _ inferInstance
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    let D := derivedSeries H i
    let K := derivedSeries H (i + 1)
    let f := QuotientGroup.mk' K
    let A := D.map f
    have : A.Normal := (derivedSeries_normal H i).map f (QuotientGroup.mk'_surjective K)
    have : IsMulCommutative A := by
      apply Subgroup.commutator_self_eq_bot_iff.mp
      change ⁅D.map f, D.map f⁆ = ⊥
      rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff]
      exact le_of_eq (by rw [QuotientGroup.ker_mk']; rfl)
    let u : A := ⟨f z, ⟨z, ih, rfl⟩⟩
    by_contra hn
    have hfz : f z ≠ 1 := fun he => hn ((QuotientGroup.eq_one_iff z).mp he)
    have hu : orderOf (f z) = 5 := (Nat.prime_five.eq_one_or_self_of_dvd _
      (hz ▸ orderOf_map_dvd f z)).resolve_left (fun he => hfz (orderOf_eq_one_iff.mp he))
    have hu' : orderOf u = 5 := (Subgroup.orderOf_coe u).symm.trans hu
    have hpg : IsPGroup 5 (Subgroup.zpowers u) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hu', pow_one])
    obtain ⟨P, hP⟩ := hpg.exists_le_sylow
    let : (P : Subgroup A).Characteristic :=
      P.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
    let B := (P : Subgroup A).map A.subtype
    have hPcard : Nat.card (P : Subgroup A) = 5 := by
      obtain ⟨j, hj⟩ := P.isPGroup'.exists_card_eq
      have hj2 : ¬ 2 ≤ j := fun hge => hsq <| (Nat.pow_dvd_pow 5 hge).trans <| hj ▸
        ((P : Subgroup A).card_subgroup_dvd_card.trans <| A.card_subgroup_dvd_card.trans
          K.card_quotient_dvd_card)
      have huP : 5 ∣ Nat.card (P : Subgroup A) := by
        simpa only [Nat.card_zpowers, hu'] using Subgroup.card_dvd_of_le hP
      rcases j with _ | j
      · rw [hj, pow_zero, Nat.dvd_one] at huP
        exact (Nat.prime_five.ne_one huP).elim
      · have : j = 0 := by omega
        simpa [this] using hj
    have : IsCyclic B := isCyclic_of_card_dvd_prime (p := 5) (by
      rw [show Nat.card B = _ from Subgroup.card_map_of_injective A.subtype_injective, hPcard])
    have hm := orderOf_image_dvd_three_local f B hts hsz
      (show f z ∈ B from ⟨u, hP (Subgroup.mem_zpowers u), rfl⟩)
    rw [hu] at hm
    have := Nat.le_of_dvd (by decide : 0 < 3) hm
    omega

end OMA.SolvableAhLemma9

open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
open OMA.SolvableAhLemma9

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1.H3 := by
  intro G _ _ _ h x k hc
  classical
  let C := Subgroup.centralizer ({x} : Set G)
  have hoddC : Odd (Nat.card C) := by
    rw [hc]
    exact ((by decide : Odd 3).pow).mul (by decide : Odd 5)
  have h5C : 5 ∣ Nat.card C := hc ▸ dvd_mul_left 5 (3 ^ (k + 1))
  have h5x : 5 ∣ orderOf x :=
    prime_dvd_orderOf_of_odd_centralizer h hoddC Nat.prime_five (by decide) h5C
  have hx_dvd : orderOf x ∣ 3 ^ (k + 1) * 5 := by
    have hxc : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
    rw [← hc, ← Subgroup.orderOf_mk x hxc]
    exact orderOf_dvd_natCard (⟨x, hxc⟩ : C)
  obtain ⟨m, hm⟩ := h5x
  have hm_dvd : m ∣ 3 ^ (k + 1) := by
    have h1 : 5 * m ∣ 5 * 3 ^ (k + 1) := by rw [← hm, mul_comm]; exact hx_dvd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) h1
  have hm_pos : 0 < m := by
    have := orderOf_pos x
    omega
  have hm_cop5 : m.Coprime 5 :=
    ((by decide : Nat.Coprime 3 5).pow_left (k + 1)).coprime_dvd_left hm_dvd
  have hm_cop4 : m.Coprime 4 :=
    ((by decide : Nat.Coprime 3 4).pow_left (k + 1)).coprime_dvd_left hm_dvd
  let x3 : G := x ^ 5
  let x5 : G := x ^ m
  have hx3_ord : orderOf x3 = m := by
    dsimp [x3]
    rw [orderOf_pow_of_dvd (by decide : 5 ≠ 0) ⟨m, hm⟩, hm, Nat.mul_div_cancel_left m (by decide)]
  have hx5_ord : orderOf x5 = 5 := by
    dsimp [x5]
    rw [orderOf_pow_of_dvd hm_pos.ne' ⟨5, by rw [hm, mul_comm]⟩, hm, Nat.mul_div_cancel _ hm_pos]
  have hx5_pow : x5 ^ 5 = 1 := by
    rw [← hx5_ord, pow_orderOf_eq_one]
  -- `C_G(x3) ∩ C_G(x5) = C_G(x)`.
  have hgen : Nat.Coprime (5 + m) (orderOf x) := by
    rw [hm, Nat.coprime_mul_iff_right]
    exact ⟨by simpa using hm_cop5, by simpa [Nat.add_comm] using hm_cop5.symm⟩
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime (x := x) hgen
  have hinf_eq : Subgroup.centralizer ({x3} : Set G) ⊓ Subgroup.centralizer ({x5} : Set G) = C := by
    apply le_antisymm
    · intro u hu
      have h3u : Commute u x3 := Subgroup.mem_centralizer_singleton_iff.mp hu.1
      have h5u : Commute u x5 := Subgroup.mem_centralizer_singleton_iff.mp hu.2
      have hprod := h3u.mul_right h5u
      dsimp [x3, x5] at hprod
      rw [← pow_add] at hprod
      exact Subgroup.mem_centralizer_singleton_iff.mpr (ha ▸ hprod.pow_right a)
    · intro u hu
      have hux : Commute u x := Subgroup.mem_centralizer_singleton_iff.mp hu
      exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr (hux.pow_right 5),
        Subgroup.mem_centralizer_singleton_iff.mpr (hux.pow_right m)⟩
  -- `5 ^ 2 ∤ |H|` where `H = C_G(x3)`.
  let H := Subgroup.centralizer ({x3} : Set G)
  let _ : Fintype H := Fintype.ofFinite H
  have hx5H : x5 ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl x).pow_pow m 5)
  let z : H := ⟨x5, hx5H⟩
  have hz_ord : orderOf z = 5 := (Subgroup.orderOf_mk x5 hx5H).trans hx5_ord
  have hnot_sq5 : ¬ 5 ^ 2 ∣ Nat.card H := by
    let D := Subgroup.centralizer ({z} : Set H)
    let emb : D →* C :=
      { toFun := fun u => ⟨u.1.1, by
          rw [← hinf_eq]
          exact ⟨u.1.2, Subgroup.mem_centralizer_singleton_iff.mpr
            (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hdvd : Nat.card D ∣ Nat.card C := Subgroup.card_dvd_of_injective emb (fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun v : C => (v : G)) e)))
    intro hsq
    have h25 : 5 ^ 2 ∣ Nat.card C :=
      (prime_sq_dvd_centralizer_of_prime_sq_dvd Nat.prime_five hz_ord hsq).trans hdvd
    rw [hc] at h25
    have h53 : 5 ∣ 3 ^ (k + 1) := by
      have h5' : 5 * 5 ∣ 5 * 3 ^ (k + 1) := by
        simpa only [pow_two, mul_comm] using h25
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) h5'
    have h53' : 5 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h53
    norm_num at h53'
  -- Local anti-homogeneity gives `g ∈ H` with `g * x5 * g⁻¹ = x5 ^ 2`.
  have hx5sq_ord : orderOf (x5 ^ 2) = 5 := by
    have hd : orderOf (x5 ^ 2) ∣ 5 := orderOf_dvd_of_pow_eq_one (by
      rw [← pow_mul, mul_comm, pow_mul, hx5_pow, one_pow])
    refine (Nat.dvd_prime Nat.prime_five).mp hd |>.resolve_left ?_
    intro h1
    have hsq1 : x5 ^ 2 = 1 := orderOf_eq_one_iff.mp h1
    have h52 : 5 ∣ 2 := hx5_ord ▸ orderOf_dvd_of_pow_eq_one hsq1
    norm_num at h52
  have hzpow_sq : Subgroup.zpowers x5 = Subgroup.zpowers (x5 ^ 2) := by
    apply le_antisymm
    · rw [Subgroup.zpowers_le]
      have h6 : (x5 ^ 2) ^ 3 = x5 := by
        rw [← pow_mul, show 2 * 3 = 5 + 1 by decide, pow_add, hx5_pow, one_mul, pow_one]
      have hmem : (x5 ^ 2) ^ 3 ∈ Subgroup.zpowers (x5 ^ 2) := Subgroup.npow_mem_zpowers (x5 ^ 2) 3
      rwa [h6] at hmem
    · rw [Subgroup.zpowers_le]
      exact Subgroup.npow_mem_zpowers x5 2
  have hx35_comm : Commute x3 x5 := (Commute.refl x).pow_pow 5 m
  have hco35 : (orderOf x3).Coprime (orderOf x5) := by rw [hx3_ord, hx5_ord]; exact hm_cop5
  have hco35sq : (orderOf x3).Coprime (orderOf (x5 ^ 2)) := by
    rw [hx3_ord, hx5sq_ord]; exact hm_cop5
  obtain ⟨g, hgx3, hgx5⟩ := exists_conj_of_card_centralizer_inf_eq h hx35_comm
    (hx35_comm.pow_right 2) hco35 hco35sq
    (by rw [centralizer_singleton_eq_of_zpowers_eq hzpow_sq])
  -- `g ^ 4 ∈ C` has odd order `r`, so `s := g ^ r ∈ H` has order `4` and `s ^ 2 * x5 * (s ^ 2)⁻¹ = x5 ^ 4`.
  have hgH : g ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr hgx3
  have hg4_x5 : g ^ 4 * x5 * (g ^ 4)⁻¹ = x5 := by
    rw [pow_conj_sq hgx5, show (2 : ℕ) ^ 4 = 16 by decide]
    simpa using pow_sixteen_pow_eq_self hx5_pow 1
  have hg4C : g ^ 4 ∈ C := by
    rw [← hinf_eq]
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ((show Commute g x3 from hgx3).pow_left 4),
      Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hg4_x5)⟩
  let r := orderOf (g ^ 4)
  have hr_odd : Odd r := by
    have hd : r ∣ Nat.card C := by
      rw [show r = orderOf (⟨g ^ 4, hg4C⟩ : C) from (Subgroup.orderOf_mk (g ^ 4) hg4C).symm]
      exact orderOf_dvd_natCard (⟨g ^ 4, hg4C⟩ : C)
    exact hoddC.of_dvd_nat hd
  let s : G := g ^ r
  have hsH : s ∈ H := H.pow_mem hgH r
  have hs4 : s ^ 4 = 1 := by
    dsimp [s]
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_orderOf_eq_one (g ^ 4)
  have hs2_x5 : s ^ 2 * x5 * (s ^ 2)⁻¹ = x5 ^ 4 := by
    obtain ⟨q, hq⟩ := hr_odd
    have hpow : s ^ 2 = g ^ (2 * r) := by dsimp [s]; rw [← pow_mul, mul_comm]
    rw [hpow, pow_conj_sq hgx5, hq]
    have hexp : 2 ^ (2 * (2 * q + 1)) = 16 ^ q * 4 := by
      rw [show 2 * (2 * q + 1) = 4 * q + 2 by omega, pow_add, pow_mul]
      norm_num
    rw [hexp, pow_mul, pow_sixteen_pow_eq_self hx5_pow q]
  have hs2_ne : s ^ 2 ≠ 1 := by
    intro h1
    rw [h1, one_mul, inv_one, mul_one] at hs2_x5
    have h3 : x5 ^ 3 = 1 := by
      have he : x5 ^ 3 * x5 = 1 * x5 := by
        simpa only [← pow_succ, one_mul] using hs2_x5.symm
      exact mul_right_cancel he
    have h53 : 5 ∣ 3 := hx5_ord ▸ orderOf_dvd_of_pow_eq_one h3
    norm_num at h53
  have hs_ord : orderOf s = 4 := by
    have hd : orderOf s ∣ 4 := orderOf_dvd_of_pow_eq_one hs4
    have hpos : 0 < orderOf s := orderOf_pos s
    have hle : orderOf s ≤ 4 := Nat.le_of_dvd (by decide) hd
    interval_cases ho : orderOf s
    · exact (hs2_ne (by rw [orderOf_eq_one_iff.mp ho, one_pow])).elim
    · exact (hs2_ne (ho ▸ pow_orderOf_eq_one s)).elim
    · norm_num at hd
    · rfl
  -- Local anti-homogeneity conjugates `s` to `s⁻¹` inside `H`.
  have hx3s_comm : Commute x3 s := (Subgroup.mem_centralizer_singleton_iff.mp hsH).symm
  have hco3s : (orderOf x3).Coprime (orderOf s) := by rw [hx3_ord, hs_ord]; exact hm_cop4
  have hco3sinv : (orderOf x3).Coprime (orderOf s⁻¹) := by
    rw [orderOf_inv]; exact hco3s
  have hcs : Subgroup.centralizer ({s} : Set G) = Subgroup.centralizer {s⁻¹} :=
    centralizer_singleton_eq_of_zpowers_eq Subgroup.zpowers_inv.symm
  obtain ⟨t, htx3, hts⟩ := exists_conj_of_card_centralizer_inf_eq h hx3s_comm hx3s_comm.inv_right
    hco3s hco3sinv (by rw [hcs])
  have htH : t ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr htx3
  let sH : H := ⟨s, hsH⟩
  let tH : H := ⟨t, htH⟩
  have htsH : tH * sH * tH⁻¹ = sH⁻¹ := Subtype.ext hts
  have hszH : sH ^ 2 * z * (sH ^ 2)⁻¹ = z ^ 4 := Subtype.ext hs2_x5
  exact false_of_solvable_not_sq_dvd_five hnot_sq5 hz_ord htsH hszH
