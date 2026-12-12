import OMAReductions.R_oeis_a036496_R1

-- Reused from the merged proof file proofs/oeis-a036496.lean of this repository (Apache 2.0): that file proves the
-- target of this reduction; this step is one half of it, and only the declarations that half needs are kept.

open OMA.S_oeis_a036496

namespace OEIS_A036496_Proof

open scoped BigOperators

/-! ### Part 1: Universal perimeter lower bound `2 * (Ly + Lx + Lz) ≤ perimeter S` -/

private def Lx (S : Finset (ℤ × ℤ)) : ℕ := (S.image Prod.fst).card
private def Ly (S : Finset (ℤ × ℤ)) : ℕ := (S.image Prod.snd).card
private def Lz (S : Finset (ℤ × ℤ)) : ℕ := (S.image fun p => p.1 + p.2).card

private lemma perimeter_eq_sum_dirs (S : Finset (ℤ × ℤ)) :
    perimeter S = ∑ d ∈ hexDirs, (S.filter fun p => p + d ∉ S).card := by
  unfold perimeter
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.card_filter]

private lemma hexDirs_sum (f : ℤ × ℤ → ℕ) :
    ∑ d ∈ hexDirs, f d =
      f (1, 0) + f (0, 1) + f (-1, 1) + f (-1, 0) + f (0, -1) + f (1, -1) := by
  unfold hexDirs
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private lemma boundary_ge_proj (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ)
    (proj val : ℤ × ℤ → ℤ)
    (hproj : ∀ p, proj (p + d) = proj p)
    (hval : ∀ p, val p < val (p + d)) :
    (S.image proj).card ≤ (S.filter fun p => p + d ∉ S).card := by
  have hex : ∀ c ∈ S.image proj, ∃ p ∈ S.filter (fun p => p + d ∉ S), proj p = c := by
    intro c hc
    have hne : (S.filter fun p => proj p = c).Nonempty := by
      rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image (S.filter fun p => proj p = c) val hne
    rcases Finset.mem_filter.mp hp_mem with ⟨hpS, hpc⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨hpS, fun hpd => ?_⟩, hpc⟩
    have hmem' : p + d ∈ S.filter fun q => proj q = c :=
      Finset.mem_filter.mpr ⟨hpd, by rw [hproj, hpc]⟩
    have hle := hp_max (p + d) hmem'
    linarith [hval p]
  choose f hf_mem hf_proj using hex
  refine Finset.card_le_card_of_injOn (fun c => if hc : c ∈ S.image proj then f c hc else (0, 0))
    (fun c hc => by
      have hc' : c ∈ S.image proj := Finset.mem_coe.mp hc
      simp only [hc', ↓reduceDIte, Finset.mem_coe]
      exact hf_mem c hc') ?_
  intro c₁ hc₁ c₂ hc₂ heq
  have hc₁' : c₁ ∈ S.image proj := Finset.mem_coe.mp hc₁
  have hc₂' : c₂ ∈ S.image proj := Finset.mem_coe.mp hc₂
  simp only [hc₁', hc₂', ↓reduceDIte] at heq
  have h1 := hf_proj c₁ hc₁'
  have h2 := hf_proj c₂ hc₂'
  rw [heq] at h1
  exact h1.symm.trans h2

private lemma perimeter_ge_two_lines (S : Finset (ℤ × ℤ)) :
    2 * (Ly S + Lx S + Lz S) ≤ perimeter S := by
  rw [perimeter_eq_sum_dirs, hexDirs_sum]
  have h1 : Ly S ≤ (S.filter fun p => p + (1, 0) ∉ S).card :=
    boundary_ge_proj S (1, 0) Prod.snd Prod.fst (fun p => by simp) (fun p => by simp)
  have h2 : Ly S ≤ (S.filter fun p => p + (-1, 0) ∉ S).card :=
    boundary_ge_proj S (-1, 0) Prod.snd (fun p => -p.1) (fun p => by simp) (fun p => by simp)
  have h3 : Lx S ≤ (S.filter fun p => p + (0, 1) ∉ S).card :=
    boundary_ge_proj S (0, 1) Prod.fst Prod.snd (fun p => by simp) (fun p => by simp)
  have h4 : Lx S ≤ (S.filter fun p => p + (0, -1) ∉ S).card :=
    boundary_ge_proj S (0, -1) Prod.fst (fun p => -p.2) (fun p => by simp) (fun p => by simp)
  have h5 : Lz S ≤ (S.filter fun p => p + (-1, 1) ∉ S).card :=
    boundary_ge_proj S (-1, 1) (fun p => p.1 + p.2) Prod.snd
      (fun p => by simp; first | done | omega) (fun p => by simp)
  have h6 : Lz S ≤ (S.filter fun p => p + (1, -1) ∉ S).card :=
    boundary_ge_proj S (1, -1) (fun p => p.1 + p.2) (fun p => -p.2)
      (fun p => by simp; first | done | omega) (fun p => by simp)
  omega

/-! ### Part 2: Universal hook isoperimetric inequality `12 * S.card ≤ (Ly + Lx + Lz)^2 + 3` -/

private lemma hook_sum_tail (A B m : ℕ) (hm : m ≤ min A B) :
    ∑ k ∈ Finset.Ico m (min A B), (A + B - 1 - 2 * k) =
    A * B - m * (A + B - m) := by
  have hsum_range : ∀ t ≤ min A B,
      ∑ k ∈ Finset.range t, (A + B - 1 - 2 * k) = t * (A + B - t) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 : 2 * t + 1 ≤ A + B := by omega
      have h2 : t ≤ A + B := by omega
      have h3 : t + 1 ≤ A + B := by omega
      have hZ : ((t * (A + B - t) + (A + B - 1 - 2 * t) : ℕ) : ℤ) =
          (((t + 1) * (A + B - (t + 1)) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub h2, Nat.cast_sub (by omega : 2 * t ≤ A + B - 1),
          Nat.cast_sub (by omega : 1 ≤ A + B), Nat.cast_sub h3]
        push_cast
        ring
      exact_mod_cast hZ
  have hfull : ∑ k ∈ Finset.range (min A B), (A + B - 1 - 2 * k) = A * B := by
    rw [hsum_range (min A B) le_rfl]
    by_cases hAB : A ≤ B
    · rw [min_eq_left hAB, show A + B - A = B by omega]
    · rw [min_eq_right (le_of_not_ge hAB), show A + B - B = A by omega, mul_comm]
  have hsplit : ∑ k ∈ Finset.range (min A B), (A + B - 1 - 2 * k) =
      ∑ k ∈ Finset.range m, (A + B - 1 - 2 * k) +
      ∑ k ∈ Finset.Ico m (min A B), (A + B - 1 - 2 * k) := by
    rw [← Finset.sum_union]
    · congr 1
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hfull, hsum_range m hm] at hsplit
  omega

private lemma hook_sum_bound (A B C : ℕ) :
    12 * (∑ k ∈ Finset.range (min A B), min (A + B - 1 - 2 * k) C) ≤
    (A + B + C) ^ 2 + 3 := by
  have hfor_m : ∀ m ≤ min A B,
      ∑ k ∈ Finset.range (min A B), min (A + B - 1 - 2 * k) C ≤
      m * C + (A * B - m * (A + B - m)) := by
    intro m hm
    have hsplit : ∑ k ∈ Finset.range (min A B), min (A + B - 1 - 2 * k) C =
        ∑ k ∈ Finset.range m, min (A + B - 1 - 2 * k) C +
        ∑ k ∈ Finset.Ico m (min A B), min (A + B - 1 - 2 * k) C := by
      rw [← Finset.sum_union]
      · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.range m, min (A + B - 1 - 2 * k) C ≤ m * C := by
      calc
        ∑ k ∈ Finset.range m, min (A + B - 1 - 2 * k) C ≤ ∑ _k ∈ Finset.range m, C :=
          Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ = m * C := by simp
    have h2 : ∑ k ∈ Finset.Ico m (min A B), min (A + B - 1 - 2 * k) C ≤
        A * B - m * (A + B - m) := by
      rw [← hook_sum_tail A B m hm]
      exact Finset.sum_le_sum fun _ _ => min_le_left _ _
    omega
  by_cases h1 : A + B ≤ C
  · have h := hfor_m 0 (Nat.zero_le _)
    simp only [zero_mul, Nat.sub_zero, zero_add] at h
    have hZ : (12 : ℤ) * ((A : ℤ) * B) ≤ ((A : ℤ) + B + C) ^ 2 + 3 := by
      have : (A : ℤ) + B ≤ C := by exact_mod_cast h1
      nlinarith [sq_nonneg ((A : ℤ) - B)]
    have hN : 12 * (A * B) ≤ (A + B + C) ^ 2 + 3 := by exact_mod_cast hZ
    omega
  · by_cases h2 : 2 * min A B ≤ A + B - C
    · have h := hfor_m (min A B) le_rfl
      have hABm : min A B * (A + B - min A B) = A * B := by
        by_cases hle : A ≤ B
        · rw [min_eq_left hle, show A + B - A = B by omega]
        · rw [min_eq_right (le_of_not_ge hle), show A + B - B = A by omega, mul_comm]
      rw [hABm, Nat.sub_self, add_zero] at h
      have hZ : (12 : ℤ) * ((min A B : ℕ) * C : ℤ) ≤ ((A : ℤ) + B + C) ^ 2 + 3 := by
        by_cases hle : A ≤ B
        · rw [min_eq_left hle] at h2 ⊢
          have : (2 : ℤ) * A ≤ A + B - C := by omega
          nlinarith [sq_nonneg ((A : ℤ) - C)]
        · rw [min_eq_right (le_of_not_ge hle)] at h2 ⊢
          have : (2 : ℤ) * B ≤ A + B - C := by omega
          nlinarith [sq_nonneg ((B : ℤ) - C)]
      have hN : 12 * (min A B * C) ≤ (A + B + C) ^ 2 + 3 := by exact_mod_cast hZ
      omega
    · let m := (A + B - C) / 2
      have hm_le : m ≤ min A B := by omega
      have h := hfor_m m hm_le
      have hm_le_AB : m * (A + B - m) ≤ A * B := by
        have hleA : m ≤ A := le_trans hm_le (min_le_left _ _)
        have hleB : m ≤ B := le_trans hm_le (min_le_right _ _)
        have hZ : (m : ℤ) * ((A : ℤ) + B - m) ≤ (A : ℤ) * B := by
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ A - m by omega) (show (0 : ℤ) ≤ B - m by omega)]
        have hZ' : ((m * (A + B - m) : ℕ) : ℤ) ≤ ((A * B : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : m ≤ A + B), Nat.cast_add, Nat.cast_mul]
          exact hZ
        exact_mod_cast hZ'
      have hZ : (12 : ℤ) * ((m : ℤ) * C + (A * B - m * (A + B - m))) ≤ ((A : ℤ) + B + C) ^ 2 + 3 := by
        set d : ℤ := ((A : ℤ) + B - C) - 2 * m
        have hd : d = 0 ∨ d = 1 := by
          have : (A + B - C) % 2 = 0 ∨ (A + B - C) % 2 = 1 := by omega
          omega
        have hd_sq : d ^ 2 ≤ 1 := by rcases hd with h | h <;> rw [h] <;> norm_num
        have h2m : (2 : ℤ) * m = (A : ℤ) + B - C - d := by omega
        nlinarith [sq_nonneg ((A : ℤ) - B), sq_nonneg ((B : ℤ) - C), sq_nonneg ((C : ℤ) - A)]
      have hN : 12 * (m * C + (A * B - m * (A + B - m))) ≤ (A + B + C) ^ 2 + 3 := by
        have hcast : ((m * C + (A * B - m * (A + B - m)) : ℕ) : ℤ) =
            (m : ℤ) * C + ((A : ℤ) * B - (m : ℤ) * ((A : ℤ) + B - m)) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm_le_AB, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub (by omega : m ≤ A + B), Nat.cast_add]
        have hZ' : ((12 * (m * C + (A * B - m * (A + B - m))) : ℕ) : ℤ) ≤ (((A + B + C) ^ 2 + 3 : ℕ) : ℤ) := by
          rw [Nat.cast_mul, hcast]
          push_cast
          linarith
        exact_mod_cast hZ'
      omega

private lemma isoperimetric_lower (S : Finset (ℤ × ℤ)) :
    12 * S.card ≤ (Ly S + Lx S + Lz S) ^ 2 + 3 := by
  let X := S.image Prod.fst
  let Y := S.image Prod.snd
  let Z := S.image fun p => p.1 + p.2
  let A := X.card
  let B := Y.card
  let C := Z.card
  have hgoal : Ly S + Lx S + Lz S = A + B + C := by
    unfold Lx Ly Lz; dsimp only [A, B, C, X, Y, Z]; omega
  rw [hgoal]
  by_cases hS : S = ∅
  · subst hS; simp
  let eX : Fin A ≃o X := X.orderIsoOfFin rfl
  let eY : Fin B ≃o Y := Y.orderIsoOfFin rfl
  let ix (p : ℤ × ℤ) : ℕ :=
    if h : p.1 ∈ X then (eX.symm ⟨p.1, h⟩).val else 0
  let iy (p : ℤ × ℤ) : ℕ :=
    if h : p.2 ∈ Y then (eY.symm ⟨p.2, h⟩).val else 0
  have hix_lt : ∀ p ∈ S, ix p < A := fun p hp => by
    have hx : p.1 ∈ X := Finset.mem_image_of_mem Prod.fst hp
    simp only [ix, hx, ↓reduceDIte]
    exact (eX.symm ⟨p.1, hx⟩).isLt
  have hiy_lt : ∀ p ∈ S, iy p < B := fun p hp => by
    have hy : p.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hp
    simp only [iy, hy, ↓reduceDIte]
    exact (eY.symm ⟨p.2, hy⟩).isLt
  have hix_mono : ∀ p ∈ S, ∀ q ∈ S, ix p < ix q → p.1 < q.1 := by
    intro p hp q hq hlt
    have hpx : p.1 ∈ X := Finset.mem_image_of_mem Prod.fst hp
    have hqx : q.1 ∈ X := Finset.mem_image_of_mem Prod.fst hq
    simp only [ix, hpx, hqx, ↓reduceDIte] at hlt
    have h1 : eX.symm ⟨p.1, hpx⟩ < eX.symm ⟨q.1, hqx⟩ := hlt
    have h2 : (⟨p.1, hpx⟩ : X) < ⟨q.1, hqx⟩ := (eX.symm.lt_iff_lt).mp h1
    exact h2
  have hiy_mono : ∀ p ∈ S, ∀ q ∈ S, iy p < iy q → p.2 < q.2 := by
    intro p hp q hq hlt
    have hpy : p.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hp
    have hqy : q.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hq
    simp only [iy, hpy, hqy, ↓reduceDIte] at hlt
    have h1 : eY.symm ⟨p.2, hpy⟩ < eY.symm ⟨q.2, hqy⟩ := hlt
    have h2 : (⟨p.2, hpy⟩ : Y) < ⟨q.2, hqy⟩ := (eY.symm.lt_iff_lt).mp h1
    exact h2
  have hix_inj : ∀ p ∈ S, ∀ q ∈ S, ix p = ix q → p.1 = q.1 := by
    intro p hp q hq heq
    have hpx : p.1 ∈ X := Finset.mem_image_of_mem Prod.fst hp
    have hqx : q.1 ∈ X := Finset.mem_image_of_mem Prod.fst hq
    simp only [ix, hpx, hqx, ↓reduceDIte] at heq
    have h1 : eX.symm ⟨p.1, hpx⟩ = eX.symm ⟨q.1, hqx⟩ := Fin.ext heq
    exact congrArg Subtype.val (eX.symm.injective h1)
  have hiy_inj : ∀ p ∈ S, ∀ q ∈ S, iy p = iy q → p.2 = q.2 := by
    intro p hp q hq heq
    have hpy : p.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hp
    have hqy : q.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hq
    simp only [iy, hpy, hqy, ↓reduceDIte] at heq
    have h1 : eY.symm ⟨p.2, hpy⟩ = eY.symm ⟨q.2, hqy⟩ := Fin.ext heq
    exact congrArg Subtype.val (eY.symm.injective h1)
  let hIdx (p : ℤ × ℤ) : ℕ := min (ix p) (B - 1 - iy p)
  have hScard : S.card = ∑ k ∈ Finset.range (min A B), (S.filter fun p => hIdx p = k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hp
        have h1 := hix_lt p hp
        have h2 := hiy_lt p hp
        exact ⟨hIdx p, by simp only [hIdx]; omega, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hHook_le : ∀ k ∈ Finset.range (min A B),
      (S.filter fun p => hIdx p = k).card ≤ min (A + B - 1 - 2 * k) C := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine le_min ?_ ?_
    · let H := S.filter fun p => hIdx p = k
      let H1 := H.filter fun p => ix p = k
      let H2 := H.filter fun p => ix p ≠ k
      have hHsplit : H.card = H1.card + H2.card := by
        simpa [H1, H2] using (Finset.card_filter_add_card_filter_not (s := H) (p := fun p => ix p = k)).symm
      have hH1 : H1.card ≤ B - k := by
        have hsub : H1.image iy ⊆ Finset.range (B - k) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have hpH := (Finset.mem_filter.mp hp).1
          have hpS := (Finset.mem_filter.mp hpH).1
          have hidx := (Finset.mem_filter.mp hpH).2
          have hylt := hiy_lt p hpS
          simp only [hIdx] at hidx
          rw [Finset.mem_range]
          omega
        have hinj : Set.InjOn iy (H1 : Set (ℤ × ℤ)) := by
          intro p hp q hq heq
          have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          have hpx := (Finset.mem_filter.mp hp).2
          have hqx := (Finset.mem_filter.mp hq).2
          exact Prod.ext (hix_inj p hpS q hqS (hpx.trans hqx.symm)) (hiy_inj p hpS q hqS heq)
        calc
          H1.card = (H1.image iy).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (B - k)).card := Finset.card_le_card hsub
          _ = B - k := Finset.card_range _
      have hH2 : H2.card ≤ A - 1 - k := by
        have hsub : H2.image ix ⊆ Finset.Ico (k + 1) A := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          have hpH := (Finset.mem_filter.mp hp).1
          have hpS := (Finset.mem_filter.mp hpH).1
          have hidx := (Finset.mem_filter.mp hpH).2
          have hne := (Finset.mem_filter.mp hp).2
          have hxlt := hix_lt p hpS
          simp only [hIdx] at hidx
          rw [Finset.mem_Ico]
          omega
        have hinj : Set.InjOn ix (H2 : Set (ℤ × ℤ)) := by
          intro p hp q hq heq
          have hpH := (Finset.mem_filter.mp hp).1
          have hqH := (Finset.mem_filter.mp hq).1
          have hpS := (Finset.mem_filter.mp hpH).1
          have hqS := (Finset.mem_filter.mp hqH).1
          have hidxp := (Finset.mem_filter.mp hpH).2
          have hidxq := (Finset.mem_filter.mp hqH).2
          have hnep := (Finset.mem_filter.mp hp).2
          have hneq := (Finset.mem_filter.mp hq).2
          have hyltp := hiy_lt p hpS
          have hyltq := hiy_lt q hqS
          simp only [hIdx] at hidxp hidxq
          have hiypq : iy p = iy q := by omega
          exact Prod.ext (hix_inj p hpS q hqS heq) (hiy_inj p hpS q hqS hiypq)
        calc
          H2.card = (H2.image ix).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico (k + 1) A).card := Finset.card_le_card hsub
          _ = A - (k + 1) := Nat.card_Ico _ _
          _ = A - 1 - k := by omega
      change H.card ≤ A + B - 1 - 2 * k
      omega
    · let H := S.filter fun p => hIdx p = k
      have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 + p.2) (H : Set (ℤ × ℤ)) := by
        intro p hp q hq heq
        have hpS := (Finset.mem_filter.mp hp).1
        have hqS := (Finset.mem_filter.mp hq).1
        have hidxp := (Finset.mem_filter.mp hp).2
        have hidxq := (Finset.mem_filter.mp hq).2
        have hyltp := hiy_lt p hpS
        have hyltq := hiy_lt q hqS
        simp only [hIdx] at hidxp hidxq
        have hle_or : (ix p ≤ ix q ∧ iy p ≤ iy q) ∨ (ix q ≤ ix p ∧ iy q ≤ iy p) := by omega
        rcases hle_or with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hx' : p.1 ≤ q.1 := by
            rcases lt_or_eq_of_le hx with h | h
            · exact le_of_lt (hix_mono p hpS q hqS h)
            · exact le_of_eq (hix_inj p hpS q hqS h)
          have hy' : p.2 ≤ q.2 := by
            rcases lt_or_eq_of_le hy with h | h
            · exact le_of_lt (hiy_mono p hpS q hqS h)
            · exact le_of_eq (hiy_inj p hpS q hqS h)
          have hpe : p.1 + p.2 = q.1 + q.2 := heq
          exact Prod.ext (by linarith) (by linarith)
        · have hx' : q.1 ≤ p.1 := by
            rcases lt_or_eq_of_le hx with h | h
            · exact le_of_lt (hix_mono q hqS p hpS h)
            · exact le_of_eq (hix_inj q hqS p hpS h)
          have hy' : q.2 ≤ p.2 := by
            rcases lt_or_eq_of_le hy with h | h
            · exact le_of_lt (hiy_mono q hqS p hpS h)
            · exact le_of_eq (hiy_inj q hqS p hpS h)
          have hpe : p.1 + p.2 = q.1 + q.2 := heq
          exact Prod.ext (by linarith) (by linarith)
      calc
        H.card = (H.image fun p => p.1 + p.2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Z.card := Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  calc
    12 * S.card = 12 * ∑ k ∈ Finset.range (min A B), (S.filter fun p => hIdx p = k).card := by
      rw [hScard]
    _ ≤ 12 * ∑ k ∈ Finset.range (min A B), min (A + B - 1 - 2 * k) C :=
      Nat.mul_le_mul_left 12 (Finset.sum_le_sum hHook_le)
    _ ≤ (A + B + C) ^ 2 + 3 := hook_sum_bound A B C

/-! ### Part 3: Spiral geometry, connectedness, perimeter = `2 * a n`, and `(a n - 1)^2 + 3 < 12 * n` -/

private def hexNorm (p : ℤ × ℤ) : ℤ := max (max |p.1| |p.2|) |p.1 + p.2|

private lemma hexNorm_le_iff {p : ℤ × ℤ} {k : ℤ} :
    hexNorm p ≤ k ↔
      -k ≤ p.1 ∧ p.1 ≤ k ∧ -k ≤ p.2 ∧ p.2 ≤ k ∧ -k ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ k := by
  simp only [hexNorm, max_le_iff, abs_le]
  tauto

private lemma hexNorm_ge_of_coord {p : ℤ × ℤ} {k : ℤ} (hk : 0 ≤ k)
    (h : p.1 = k ∨ p.1 = -k ∨ p.2 = k ∨ p.2 = -k ∨ p.1 + p.2 = k ∨ p.1 + p.2 = -k) :
    k ≤ hexNorm p := by
  unfold hexNorm
  rcases h with h | h | h | h | h | h
  · exact le_trans (by rw [h, abs_of_nonneg hk]) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (by rw [h, abs_neg, abs_of_nonneg hk]) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (by rw [h, abs_of_nonneg hk]) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (by rw [h, abs_neg, abs_of_nonneg hk]) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (by rw [h, abs_of_nonneg hk]) (le_max_right _ _)
  · exact le_trans (by rw [h, abs_neg, abs_of_nonneg hk]) (le_max_right _ _)

private lemma ring_mono_mul {a b : ℕ} (h : a ≤ b) : 3 * a * (a - 1) ≤ 3 * b * (b - 1) :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 3 h) (Nat.sub_le_sub_right h 1)

private lemma ring_zero : ring 0 = 0 := by
  unfold ring; simp

private lemma ring_eq {i k : ℕ} (hk : 1 ≤ k) (h1 : 3 * k * (k - 1) < i) (h2 : i ≤ 3 * k * (k + 1)) :
    ring i = k := by
  unfold ring
  have hfilt : (Finset.Icc 1 i).filter (fun r => 3 * r * (r - 1) < i) = Finset.Icc 1 k := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr1, _⟩, hlt⟩
      refine ⟨hr1, ?_⟩
      by_contra hgt
      have hge : k + 1 ≤ r := by omega
      have hmono := ring_mono_mul hge
      simp only [Nat.add_sub_cancel] at hmono
      have : 3 * (k + 1) * k = 3 * k * (k + 1) := by ring
      omega
    · rintro ⟨hr1, hrk⟩
      have hmono := ring_mono_mul hrk
      have hki : k ≤ i := by
        cases k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            have h1' : 3 * (m + 2) * (m + 1) < i := by
              simpa [Nat.add_sub_cancel] using h1
            have : m + 2 ≤ 3 * (m + 2) * (m + 1) := by nlinarith
            omega
      exact ⟨⟨hr1, by omega⟩, by omega⟩
  rw [hfilt, Nat.card_Icc]
  omega

private lemma ring_spec (i : ℕ) (hi : 1 ≤ i) :
    1 ≤ ring i ∧ 3 * ring i * (ring i - 1) < i ∧ i ≤ 3 * ring i * (ring i + 1) := by
  have hex : ∃ k, 1 ≤ k ∧ i ≤ 3 * k * (k + 1) := ⟨i, hi, by nlinarith⟩
  classical
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have h1 : 3 * k * (k - 1) < i := by
    by_cases hk1 : k = 1
    · rw [hk1]; omega
    · have hmin := Nat.find_min hex (m := k - 1) (by omega)
      push Not at hmin
      have := hmin (by omega)
      have heq : k - 1 + 1 = k := by omega
      rw [heq] at this
      have hmul : 3 * (k - 1) * k = 3 * k * (k - 1) := by ring
      omega
  have hreq : ring i = k := ring_eq hk.1 h1 hk.2
  rw [hreq]
  exact ⟨hk.1, h1, hk.2⟩

private lemma spiral_hexNorm (i : ℕ) : hexNorm (spiral i) = (ring i : ℤ) := by
  by_cases hi : i = 0
  · subst hi; simp [spiral, hexNorm, ring_zero]
  have ⟨hk1, h1, h2⟩ := ring_spec i (by omega)
  have hkZ : (1 : ℤ) ≤ (ring i : ℤ) := by exact_mod_cast hk1
  set k : ℤ := (ring i : ℤ)
  set j : ℤ := (i : ℤ) - 3 * k * (k - 1) - 1
  have hj_lo : 0 ≤ j := by
    have hsub : ((ring i - 1 : ℕ) : ℤ) = k - 1 := Nat.cast_sub hk1
    have hZ : ((3 * ring i * (ring i - 1) : ℕ) : ℤ) < (i : ℤ) := by exact_mod_cast h1
    push_cast [hsub] at hZ; linarith
  have hj_hi : j ≤ 6 * k - 1 := by
    have hZ : (i : ℤ) ≤ ((3 * ring i * (ring i + 1) : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at hZ; nlinarith
  set u : ℤ := j - (k - 1)
  have hsp : spiral i =
      if j ≤ k - 1 then (k, 1 - k + j)
      else if u ≤ k then (k - u, u)
      else if u ≤ 2 * k then (k - u, k)
      else if u ≤ 3 * k then (-k, 3 * k - u)
      else if u ≤ 4 * k then (u - 4 * k, 3 * k - u)
      else (u - 4 * k, -k) := by
    unfold spiral
    simp only [hi, ↓reduceIte, k, j, u]
  rw [hsp]
  split_ifs with c0 c1 c2 c3 c4
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inl rfl))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inl rfl))))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inl rfl)))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp; first | done | omega)))))))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

-- Consecutive spiral points are adjacent in hexGraph!
-- Injectivity of `spiral`
-- Surjectivity of `spiral` onto each hex ball `{p | hexNorm p ≤ k}`
-- Connectedness of `S n = (Finset.range n).image spiral`
private def S (n : ℕ) : Finset (ℤ × ℤ) := (Finset.range n).image spiral

-- Exact bound `(a n - 1)^2 + 3 < 12 * n` for all `n ≥ 1`!
private lemma a_sq_lt (n : ℕ) (hn : 1 ≤ n) : (a n - 1) ^ 2 + 3 < 12 * n := by
  by_cases hn1 : n = 1
  · subst hn1
    have ha1 : a 1 = 3 := by
      unfold a; simp [Finset.range_one, spiral]
    rw [ha1]; omega
  have ⟨hk1, h1, h2⟩ := ring_spec (n - 1) (by omega)
  set k : ℕ := ring (n - 1)
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
  set j : ℤ := ((n - 1 : ℕ) : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1
  have hj_lo : 0 ≤ j := by
    have hZ : ((3 * k * (k - 1) : ℕ) : ℤ) < ((n - 1 : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast [hsub] at hZ; linarith
  have hj_hi : j ≤ 6 * (k : ℤ) - 1 := by
    have hZ : ((n - 1 : ℕ) : ℤ) ≤ ((3 * k * (k + 1) : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at hZ; nlinarith
  have hn_eq : (n : ℤ) = 3 * (k : ℤ) * ((k : ℤ) - 1) + 2 + j := by omega
  have hbound : ∀ (xlo xhi ylo yhi zlo zhi : ℤ),
      (∀ i < n, xlo ≤ (spiral i).1 ∧ (spiral i).1 ≤ xhi ∧
                ylo ≤ (spiral i).2 ∧ (spiral i).2 ≤ yhi ∧
                zlo ≤ (spiral i).1 + (spiral i).2 ∧ (spiral i).1 + (spiral i).2 ≤ zhi) →
      (a n : ℤ) ≤ (xhi - xlo + 1) + (yhi - ylo + 1) + (zhi - zlo + 1) := by
    intro xlo xhi ylo yhi zlo zhi hall
    have hcard_sub : ∀ (f : ℕ → ℤ) (lo hi : ℤ), lo ≤ hi + 1 →
        (∀ i < n, lo ≤ f i ∧ f i ≤ hi) →
        (((Finset.range n).image f).card : ℤ) ≤ hi - lo + 1 := by
      intro f lo hi hlo hf
      have hsub' : (Finset.range n).image f ⊆ Finset.Icc lo hi := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, hi', rfl⟩
        exact Finset.mem_Icc.mpr (hf i (Finset.mem_range.mp hi'))
      have hle := Finset.card_le_card hsub'
      rw [Int.card_Icc] at hle
      have hZ : (((Finset.range n).image f).card : ℤ) ≤ ((hi + 1 - lo).toNat : ℤ) := by
        exact_mod_cast hle
      rw [Int.toNat_of_nonneg (by omega)] at hZ
      omega
    have hx := hcard_sub (fun i => (spiral i).1) xlo xhi (by have := hall 0 (by omega); omega)
      (fun i hi => ⟨(hall i hi).1, (hall i hi).2.1⟩)
    have hy := hcard_sub (fun i => (spiral i).2) ylo yhi (by have := hall 0 (by omega); omega)
      (fun i hi => ⟨(hall i hi).2.2.1, (hall i hi).2.2.2.1⟩)
    have hz := hcard_sub (fun i => (spiral i).1 + (spiral i).2) zlo zhi
      (by have := hall 0 (by omega); omega)
      (fun i hi => ⟨(hall i hi).2.2.2.2.1, (hall i hi).2.2.2.2.2⟩)
    unfold a; push_cast; linarith
  have hpoint : ∀ i < n,
      (-((k : ℤ) - 1) ≤ (spiral i).1 ∧ (spiral i).1 ≤ (k : ℤ) - 1 ∧
       -((k : ℤ) - 1) ≤ (spiral i).2 ∧ (spiral i).2 ≤ (k : ℤ) - 1 ∧
       -((k : ℤ) - 1) ≤ (spiral i).1 + (spiral i).2 ∧ (spiral i).1 + (spiral i).2 ≤ (k : ℤ) - 1) ∨
      ∃ ji : ℤ, 0 ≤ ji ∧ ji ≤ j ∧
        spiral i =
          if ji ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + ji)
          else if ji - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - (ji - ((k : ℤ) - 1)), ji - ((k : ℤ) - 1))
          else if ji - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - (ji - ((k : ℤ) - 1)), (k : ℤ))
          else if ji - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - (ji - ((k : ℤ) - 1)))
          else if ji - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then ((ji - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - (ji - ((k : ℤ) - 1)))
          else ((ji - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
    intro i hi
    by_cases hi0 : i = 0
    · left; subst hi0; simp [spiral]; omega
    have ⟨_, hri_lo, _⟩ := ring_spec i (by omega)
    by_cases hlt : ring i < k
    · left
      have hnorm := spiral_hexNorm i
      have hle : hexNorm (spiral i) ≤ (k : ℤ) - 1 := by rw [hnorm]; omega
      exact hexNorm_le_iff.mp hle
    · right
      have hri_eq : ring i = k := by
        by_contra hne
        have hge : k + 1 ≤ ring i := by omega
        have hmono := ring_mono_mul hge
        simp only [Nat.add_sub_cancel] at hmono
        have : 3 * (k + 1) * k = 3 * k * (k + 1) := by ring
        omega
      refine ⟨(i : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1, ?_, ?_, ?_⟩
      · rw [hri_eq] at hri_lo
        have hZ : ((3 * k * (k - 1) : ℕ) : ℤ) < (i : ℤ) := by exact_mod_cast hri_lo
        push_cast [hsub] at hZ; linarith
      · omega
      · unfold spiral; simp only [hi0, ↓reduceIte, hri_eq]
  have ha_ub :
      (j < (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ) - 2) ∨
      ((k : ℤ) - 1 ≤ j ∧ j < 2 * (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ) - 1) ∨
      (2 * (k : ℤ) - 1 ≤ j ∧ j < 3 * (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ)) ∨
      (3 * (k : ℤ) - 1 ≤ j ∧ j < 4 * (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ) + 1) ∨
      (4 * (k : ℤ) - 1 ≤ j ∧ j < 5 * (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ) + 2) ∨
      (5 * (k : ℤ) - 1 ≤ j ∧ (a n : ℤ) ≤ 6 * (k : ℤ) + 3) := by
    by_cases c0 : j < (k : ℤ) - 1
    · left; refine ⟨c0, ?_⟩
      have := hbound (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) ((k : ℤ) - 1) (-((k : ℤ) - 1)) ((k : ℤ) - 1) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    by_cases c1 : j < 2 * (k : ℤ) - 1
    · right; left; refine ⟨by omega, c1, ?_⟩
      have := hbound (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) ((k : ℤ) - 1) (-((k : ℤ) - 1)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    by_cases c2 : j < 3 * (k : ℤ) - 1
    · right; right; left; refine ⟨by omega, c2, ?_⟩
      have := hbound (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    by_cases c3 : j < 4 * (k : ℤ) - 1
    · right; right; right; left; refine ⟨by omega, c3, ?_⟩
      have := hbound (-(k : ℤ)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    by_cases c4 : j < 5 * (k : ℤ) - 1
    · right; right; right; right; left; refine ⟨by omega, c4, ?_⟩
      have := hbound (-(k : ℤ)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) (-(k : ℤ)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    · right; right; right; right; right; refine ⟨by omega, ?_⟩
      have := hbound (-(k : ℤ)) (k : ℤ) (-(k : ℤ)) (k : ℤ) (-(k : ℤ)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
  have ha_pos : 1 ≤ a n := by
    have h0 : (0 : ℤ) ∈ (Finset.range n).image (fun i => (spiral i).2) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    unfold a
    have := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  have hZ : (((a n - 1 : ℕ) : ℤ)) ^ 2 + 3 < 12 * (n : ℤ) := by
    rw [Nat.cast_sub ha_pos, Nat.cast_one]
    rcases ha_ub with ⟨hj, ha⟩ | ⟨hj, _, ha⟩ | ⟨hj, _, ha⟩ | ⟨hj, _, ha⟩ | ⟨hj, _, ha⟩ | ⟨hj, ha⟩ <;>
      nlinarith
  exact_mod_cast hZ

private lemma lower_bound : OMA.R_oeis_a036496_R1.H2 := by
  unfold OMA.R_oeis_a036496_R1.H2
  rintro n hn p ⟨T, hTcard, _, rfl⟩
  have hper := perimeter_ge_two_lines T
  have hiso := isoperimetric_lower T
  rw [hTcard] at hiso
  have hlt := a_sq_lt n hn
  have ha_le : a n ≤ Ly T + Lx T + Lz T := by
    by_contra hgt
    have hle : Ly T + Lx T + Lz T ≤ a n - 1 := by omega
    have hsq : (Ly T + Lx T + Lz T) ^ 2 ≤ (a n - 1) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  omega

end OEIS_A036496_Proof

theorem OMA.solution : OMA.R_oeis_a036496_R1.H2 := OEIS_A036496_Proof.lower_bound
