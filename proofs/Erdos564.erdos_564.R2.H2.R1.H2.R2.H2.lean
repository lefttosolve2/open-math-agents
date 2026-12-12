import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R2

-- Proof of Erdos564.erdos_564.R2.H2.R1.H2.R2.H2:
-- Classical Erdos-Rado (1952) double-exponential upper bound for 4-color 3-uniform Ramsey numbers:
-- R_3(l; 4) <= 2^(2^(18 * l)) for all l >= 1.
-- Proved directly by pigeonhole stepping-down from 3-uniform to 2-uniform 4-colorings
-- combined with the multicolor 2-uniform Ramsey bound R_2(l; 4) <= 4^(4 * l).

namespace NeonErdos564

open Filter

private theorem finset_card_three_ordered {α : Type*} [LinearOrder α] {e : Finset α}
    (he : e.card = 3) :
    ∃ x y z : α, x < y ∧ y < z ∧ e = {x, y, z} := by
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  let x := e.min' hne
  have hx : x ∈ e := Finset.min'_mem e hne
  let e1 := e.erase x
  have he1_card : e1.card = 2 := by rw [Finset.card_erase_of_mem hx, he]
  have he1_ne : e1.Nonempty := Finset.card_pos.mp (by omega)
  let y := e1.min' he1_ne
  have hy1 : y ∈ e1 := Finset.min'_mem e1 he1_ne
  have hxy_ne : y ≠ x := (Finset.mem_erase.mp hy1).1
  have hy : y ∈ e := (Finset.mem_erase.mp hy1).2
  have hxy : x < y := lt_of_le_of_ne (Finset.min'_le e y hy) hxy_ne.symm
  let e2 := e1.erase y
  have he2_card : e2.card = 1 := by rw [Finset.card_erase_of_mem hy1, he1_card]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp he2_card
  have hz2 : z ∈ e2 := hz_eq ▸ Finset.mem_singleton_self z
  have hyz_ne : z ≠ y := (Finset.mem_erase.mp hz2).1
  have hz1 : z ∈ e1 := (Finset.mem_erase.mp hz2).2
  have hyz : y < z := lt_of_le_of_ne (Finset.min'_le e1 z hz1) hyz_ne.symm
  refine ⟨x, y, z, hxy, hyz, ?_⟩
  have h1 : insert y e2 = e1 := Finset.insert_erase hy1
  have h2 : insert x e1 = e := Finset.insert_erase hx
  rw [← h2, ← h1, hz_eq]

private theorem exists_color_large_fiber {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset α) (φ : α → ι) (m : ℕ) (hcard : Fintype.card ι * m ≤ U.card + Fintype.card ι - 1)
    (hι : 0 < Fintype.card ι) :
    ∃ c : ι, m ≤ (U.filter (fun w => φ w = c)).card := by
  classical
  by_contra hall
  push Not at hall
  have hsum : ∑ c : ι, (U.filter (fun w => φ w = c)).card = U.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hle : ∑ c : ι, (U.filter (fun w => φ w = c)).card ≤ ∑ _c : ι, (m - 1) := by
    apply Finset.sum_le_sum
    intro c _
    have hc := hall c
    omega
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  cases m with
  | zero =>
    have h0 := hall (Fintype.card_pos_iff.mp hι).some
    omega
  | succ m' =>
    rw [Nat.add_sub_cancel] at hle
    have hmul : Fintype.card ι * (m' + 1) = Fintype.card ι * m' + Fintype.card ι := Nat.mul_succ ..
    omega

private theorem ramsey2_four_ordered {N : ℕ} (g : Fin N → Fin N → Fin 4) :
    ∀ (s : ℕ) (r : Fin 4 → ℕ) (U : Finset (Fin N)),
      (∑ c : Fin 4, r c) = s →
      4 ^ s ≤ U.card →
      ∃ c : Fin 4, ∃ T ⊆ U, T.card = r c ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → g x y = c := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro r U hs hcard
    by_cases hzero : ∃ c : Fin 4, r c = 0
    · obtain ⟨c, hc⟩ := hzero
      exact ⟨c, ∅, Finset.empty_subset _, hc.symm, by simp⟩
    · push Not at hzero
      have hspos : 1 ≤ s := by
        have h0 : 1 ≤ r 0 := Nat.pos_of_ne_zero (hzero 0)
        have hle : r 0 ≤ ∑ c : Fin 4, r c :=
          Finset.single_le_sum (fun c _ => Nat.zero_le (r c)) (Finset.mem_univ 0)
        omega
      have hUpos : 0 < U.card := lt_of_lt_of_le (by positivity) hcard
      have hUne : U.Nonempty := Finset.card_pos.mp hUpos
      let x := U.min' hUne
      have hx : x ∈ U := Finset.min'_mem U hUne
      let U' := U.erase x
      have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem hx
      have h4s : 4 ^ s = 4 * 4 ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
      have hfib_ineq : Fintype.card (Fin 4) * 4 ^ (s - 1) ≤ U'.card + Fintype.card (Fin 4) - 1 := by
        simp only [Fintype.card_fin]
        omega
      obtain ⟨c0, hc0⟩ := exists_color_large_fiber U' (fun y => g x y) (4 ^ (s - 1)) hfib_ineq (by decide)
      let U1 := U'.filter (fun y => g x y = c0)
      let r' : Fin 4 → ℕ := Function.update r c0 (r c0 - 1)
      have hr'sum : ∑ c : Fin 4, r' c = s - 1 := by
        have h1 := Finset.add_sum_erase Finset.univ r' (Finset.mem_univ c0)
        have h2 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ c0)
        have hrest : ∑ c ∈ Finset.univ.erase c0, r' c = ∑ c ∈ Finset.univ.erase c0, r c := by
          apply Finset.sum_congr rfl
          intro c hc
          exact Function.update_of_ne (Finset.mem_erase.mp hc).1 _ _
        have hrc0 : r' c0 = r c0 - 1 := Function.update_self c0 _ r
        have hpos0 : 1 ≤ r c0 := Nat.pos_of_ne_zero (hzero c0)
        omega
      obtain ⟨c, T, hTU1, hTcard, hTmono⟩ := ih (s - 1) (by omega) r' U1 hr'sum hc0
      have hU1sub : U1 ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset x U)
      by_cases hcc0 : c = c0
      · subst hcc0
        have hxT : x ∉ T := fun hxT => (Finset.mem_erase.mp (Finset.mem_filter.mp (hTU1 hxT)).1).1 rfl
        have hrc0 : r' c = r c - 1 := Function.update_self c _ r
        have hpos0 : 1 ≤ r c := Nat.pos_of_ne_zero (hzero c)
        refine ⟨c, insert x T, Finset.insert_subset_iff.mpr ⟨hx, hTU1.trans hU1sub⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hxT, hTcard, hrc0]
          omega
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | huT
          · rcases Finset.mem_insert.mp hv with rfl | hvT
            · exact (lt_irrefl _ huv).elim
            · exact (Finset.mem_filter.mp (hTU1 hvT)).2
          · rcases Finset.mem_insert.mp hv with rfl | hvT
            · have hle : x ≤ u := Finset.min'_le U u (hU1sub (hTU1 huT))
              exact (not_lt_of_ge hle huv).elim
            · exact hTmono u huT v hvT huv
      · refine ⟨c, T, hTU1.trans hU1sub, ?_, hTmono⟩
        rw [hTcard]
        dsimp only [r']
        exact Function.update_of_ne hcc0 _ _

private theorem erdos_rado_step_down {N : ℕ} (f : Finset (Fin N) → Fin 4) (M : ℕ)
    (hN : 4 ^ (M * M) + 1 ≤ N) :
    ∀ k : ℕ, k ≤ M →
      ∃ (v : Fin k → Fin N) (U : Finset (Fin N)) (g : Fin N → Fin N → Fin 4),
        StrictMono v ∧
        (∀ i : Fin k, ∀ w ∈ U, v i < w) ∧
        4 ^ (M * (M - k)) + 1 ≤ U.card ∧
        (∀ i j : Fin k, i < j → ∀ w ∈ U, f {v i, v j, w} = g (v i) (v j)) ∧
        (∀ i j r : Fin k, i < j → j < r → f {v i, v j, v r} = g (v i) (v j)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Finset.univ, fun _ _ => 0, fun i => i.elim0, fun i => i.elim0, ?_,
      fun i => i.elim0, fun i => i.elim0⟩
    simpa [Nat.sub_zero, Finset.card_univ, Fintype.card_fin] using hN
  | succ k ih =>
    intro hkM
    obtain ⟨v, U, g, hvmono, hvlt, hUcard, hUedge, hVedge⟩ := ih (by omega)
    have hUne : U.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) hUcard)
    let x := U.min' hUne
    have hxU : x ∈ U := Finset.min'_mem U hUne
    let U' := U.erase x
    have hU'card : 4 ^ (M * (M - k)) ≤ U'.card := by
      rw [Finset.card_erase_of_mem hxU]
      omega
    let φ : Fin N → (Fin k → Fin 4) := fun w i => f {v i, x, w}
    have hcard_ty : Fintype.card (Fin k → Fin 4) = 4 ^ k := by simp
    have hexp_le : k + (M * (M - (k + 1)) + 1) ≤ M * (M - k) := by
      have hstep : M * (M - k) = M * (M - (k + 1)) + M := by
        have : M - k = (M - (k + 1)) + 1 := by omega
        rw [this, Nat.mul_succ]
      omega
    have hpow_le : 4 ^ k * 4 ^ (M * (M - (k + 1)) + 1) ≤ 4 ^ (M * (M - k)) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hexp_le
    have hfib_ineq : Fintype.card (Fin k → Fin 4) * 4 ^ (M * (M - (k + 1)) + 1) ≤
        U'.card + Fintype.card (Fin k → Fin 4) - 1 := by
      rw [hcard_ty]
      have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      omega
    obtain ⟨vec, hvec⟩ := exists_color_large_fiber U' φ (4 ^ (M * (M - (k + 1)) + 1)) hfib_ineq
      (by rw [hcard_ty]; positivity)
    let U1 := U'.filter (fun w => φ w = vec)
    have hU1card : 4 ^ (M * (M - (k + 1))) + 1 ≤ U1.card := by
      have h1 : 4 ^ (M * (M - (k + 1))) + 1 ≤ 4 ^ (M * (M - (k + 1)) + 1) := by
        rw [pow_succ]
        have hpos : 1 ≤ 4 ^ (M * (M - (k + 1))) := Nat.one_le_pow _ 4 (by decide)
        omega
      exact le_trans h1 hvec
    let v' : Fin (k + 1) → Fin N := Fin.snoc (α := fun _ => Fin N) v x
    let g' : Fin N → Fin N → Fin 4 := fun a b =>
      if b = x then (if h : ∃ i : Fin k, v i = a then vec h.choose else g a b) else g a b
    have hv'_cast : ∀ i : Fin k, v' i.castSucc = v i := fun i => by simp [v']
    have hv'_last : v' (Fin.last k) = x := by simp [v']
    have hv'_mono : StrictMono v' := by
      intro i j hij
      induction i using Fin.lastCases with
      | last => exact ((Fin.le_last j).not_gt hij).elim
      | cast i =>
        induction j using Fin.lastCases with
        | last => rw [hv'_cast, hv'_last]; exact hvlt i x hxU
        | cast j => rw [hv'_cast, hv'_cast]; exact hvmono (Fin.castSucc_lt_castSucc_iff.mp hij)
    have hU1sub : U1 ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset x U)
    have hx_lt_U1 : ∀ w ∈ U1, x < w := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).1
      have hne : w ≠ x := (Finset.mem_erase.mp hw').1
      have hwU : w ∈ U := (Finset.mem_erase.mp hw').2
      exact lt_of_le_of_ne (Finset.min'_le U w hwU) hne.symm
    have hg'_old : ∀ i j : Fin k, g' (v i) (v j) = g (v i) (v j) := by
      intro i j
      have hne : v j ≠ x := (hvlt j x hxU).ne
      simp [g', hne]
    have hg'_new : ∀ i : Fin k, g' (v i) x = vec i := by
      intro i
      have hex : ∃ i' : Fin k, v i' = v i := ⟨i, rfl⟩
      have heq : hex.choose = i := hvmono.injective hex.choose_spec
      simp only [g', ↓reduceIte, hex, ↓reduceDIte, heq]
    refine ⟨v', U1, g', hv'_mono, ?_, hU1card, ?_, ?_⟩
    · intro i w hw
      induction i using Fin.lastCases with
      | last => rw [hv'_last]; exact hx_lt_U1 w hw
      | cast i => rw [hv'_cast]; exact lt_trans (hvlt i x hxU) (hx_lt_U1 w hw)
    · intro i j hij w hw
      induction i using Fin.lastCases with
      | last => exact ((Fin.le_last j).not_gt hij).elim
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [hv'_cast, hv'_last, hg'_new i]
          have hφ : φ w = vec := (Finset.mem_filter.mp hw).2
          exact congrFun hφ i
        | cast j =>
          rw [hv'_cast, hv'_cast, hg'_old i j]
          exact hUedge i j (Fin.castSucc_lt_castSucc_iff.mp hij) w (hU1sub hw)
    · intro i j r hij hjr
      induction i using Fin.lastCases with
      | last => exact ((Fin.le_last j).not_gt hij).elim
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact ((Fin.le_last r).not_gt hjr).elim
        | cast j =>
          induction r using Fin.lastCases with
          | last =>
            rw [hv'_cast, hv'_cast, hv'_last, hg'_old i j]
            exact hUedge i j (Fin.castSucc_lt_castSucc_iff.mp hij) x hxU
          | cast r =>
            rw [hv'_cast, hv'_cast, hv'_cast, hg'_old i j]
            exact hVedge i j r (Fin.castSucc_lt_castSucc_iff.mp hij)
              (Fin.castSucc_lt_castSucc_iff.mp hjr)

theorem erdos_564_H2 :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ l : ℕ in atTop,
      ∀ f : Finset (Fin (2 ^ (2 ^ (b * l)))) → Fin 4,
        ∃ S : Finset (Fin (2 ^ (2 ^ (b * l)))), S.card = l ∧
          ∃ i : Fin 4, ∀ e : Finset (Fin (2 ^ (2 ^ (b * l)))),
            e ⊆ S → e.card = 3 → f e = i := by
  refine ⟨18, by decide, eventually_atTop.2 ⟨1, ?_⟩⟩
  intro l hl f
  let M : ℕ := 4 ^ (4 * l)
  let N : ℕ := 2 ^ (2 ^ (18 * l))
  have hM_pow2 : M = 2 ^ (8 * l) := by
    dsimp only [M]
    calc (4 : ℕ) ^ (4 * l) = (2 ^ 2) ^ (4 * l) := by norm_num
      _ = 2 ^ (2 * (4 * l)) := (pow_mul 2 2 (4 * l)).symm
      _ = 2 ^ (8 * l) := by ring_nf
  have hbound : 4 ^ (M * M) + 1 ≤ N := by
    have hMM : M * M = 2 ^ (16 * l) := by
      rw [hM_pow2, ← pow_add]
      congr 1
      omega
    have h4MM : 4 ^ (M * M) = 2 ^ (2 ^ (16 * l + 1)) := by
      calc 4 ^ (M * M) = (2 ^ 2) ^ (M * M) := by norm_num
        _ = 2 ^ (2 * (M * M)) := (pow_mul 2 2 _).symm
        _ = 2 ^ (2 ^ (16 * l + 1)) := by rw [hMM, pow_succ']
    have hpow2_step : ∀ a : ℕ, 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      intro a
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      omega
    have hstep1 : 2 ^ (2 ^ (16 * l + 1)) + 1 ≤ 2 ^ (2 ^ (16 * l + 1) + 1) :=
      hpow2_step (2 ^ (16 * l + 1))
    have hexp : 2 ^ (16 * l + 1) + 1 ≤ 2 ^ (18 * l) := by
      have h1 : 2 ^ (16 * l + 1) + 1 ≤ 2 ^ (16 * l + 2) :=
        hpow2_step (16 * l + 1)
      have h2 : 2 ^ (16 * l + 2) ≤ 2 ^ (18 * l) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans h1 h2
    calc 4 ^ (M * M) + 1 = 2 ^ (2 ^ (16 * l + 1)) + 1 := by rw [h4MM]
      _ ≤ 2 ^ (2 ^ (16 * l + 1) + 1) := hstep1
      _ ≤ 2 ^ (2 ^ (18 * l)) := Nat.pow_le_pow_right (by decide) hexp
  obtain ⟨v, _, g, hvmono, _, _, _, hVedge⟩ := erdos_rado_step_down f M hbound M le_rfl
  let V : Finset (Fin N) := Finset.univ.image v
  have hVcard : V.card = 4 ^ (4 * l) := by
    rw [Finset.card_image_of_injective _ hvmono.injective, Finset.card_univ, Fintype.card_fin]
  have hrsum : ∑ _c : Fin 4, l = 4 * l := by simp [mul_comm]
  obtain ⟨c, S, hSV, hScard, hSmono⟩ :=
    ramsey2_four_ordered g (4 * l) (fun _ => l) V hrsum (le_of_eq hVcard.symm)
  refine ⟨S, hScard, c, ?_⟩
  intro e heS he3
  obtain ⟨x, y, z, hxy, hyz, rfl⟩ := finset_card_three_ordered he3
  have hxS : x ∈ S := heS (by simp)
  have hyS : y ∈ S := heS (by simp)
  have hzS : z ∈ S := heS (by simp)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hSV hxS)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hSV hyS)
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hSV hzS)
  have hij : i < j := hvmono.lt_iff_lt.mp hxy
  have hjr : j < r := hvmono.lt_iff_lt.mp hyz
  rw [hVedge i j r hij hjr]
  exact hSmono (v i) hxS (v j) hyS hxy

end NeonErdos564

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R2.H2 :=
  NeonErdos564.erdos_564_H2
