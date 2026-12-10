import OMAStatements.S_mo_373717
import Mathlib

-- Problem: Rotation set vs existence of rotation number (MathOverflow 373717)
-- Statement: statements/mo-373717.lean (declaration OMA.S_mo_373717.main)
-- Two distinct upper rotation numbers force an orbit whose average displacement does not converge.
import Mathlib

-- Problem: Rotation set vs existence of rotation number
-- Credit: @mjkang-estrella

open Filter Function Set
open scoped Topology

namespace Mo373717Ours

private noncomputable def average (F : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ((F^[n]) x - x) / (n : ℝ)

private theorem translate_int {F : ℝ → ℝ}
    (h : ∀ x, F (x + 1) = F x + 1) (x : ℝ) (k : ℤ) :
    F (x + k) = F x + k := by
  have hp : Periodic (fun y => F y - y) 1 := by
    intro y
    change F (y + 1) - (y + 1) = F y - y
    rw [h]
    ring
  have hk := (hp.int_mul k) x
  change F (x + (k : ℝ) * 1) - (x + (k : ℝ) * 1) = F x - x at hk
  rw [mul_one] at hk
  linarith

private theorem iterate_translate {F : ℝ → ℝ}
    (h : ∀ x, F (x + 1) = F x + 1) (n : ℕ) (x : ℝ) (k : ℤ) :
    (F^[n]) (x + k) = (F^[n]) x + k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, translate_int h]

private theorem average_bounds {F : ℝ → ℝ} (hc : Continuous F)
    (h : ∀ x, F (x + 1) = F x + 1) (x : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (average F x) ∧
      IsBoundedUnder (· ≥ ·) atTop (average F x) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.sub continuous_id).continuousOn
  have global (y : ℝ) : |F y - y| ≤ M := by
    let k : ℤ := ⌊y⌋
    have hk₀ : (k : ℝ) ≤ y := Int.floor_le y
    have hk₁ : y < (k : ℝ) + 1 := Int.lt_floor_add_one y
    have hy : y - (k : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have htrans := translate_int h (y - (k : ℝ)) k
    rw [sub_add_cancel] at htrans
    simpa only [Real.norm_eq_abs, Pi.sub_apply, id_eq, show F (y - (k : ℝ)) - (y - (k : ℝ)) =
      F y - y by linarith] using hM _ hy
  have grow (n : ℕ) : |(F^[n]) x - x| ≤ (n : ℝ) * M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      calc
        |F ((F^[n]) x) - x| =
            |(F ((F^[n]) x) - (F^[n]) x) + ((F^[n]) x - x)| := by
              congr 1
              ring
        _ ≤ |F ((F^[n]) x) - (F^[n]) x| + |(F^[n]) x - x| := abs_add_le _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) * M := by
          push_cast
          linarith [global ((F^[n]) x)]
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  constructor
  · apply isBoundedUnder_of_eventually_le (a := M)
    filter_upwards [hn] with n hn
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa [mul_comm] using (abs_le.mp (grow n)).2)
  · apply isBoundedUnder_of_eventually_ge (a := -M)
    filter_upwards [hn] with n hn
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    linarith [(abs_le.mp (grow n)).1]

-- Cover each unit translate repeatedly, choosing one preimage at a time.
private theorem cover_block {G : ℝ → ℝ} {I : Set ℝ}
    (hG : ∀ x, G (x + 1) = G x + 1)
    (cover : ∀ b : ℕ, b ≤ 1 → ∀ y ∈ I, ∃ x ∈ I, G x = y + (b : ℝ))
    (b : ℕ) (hb : b ≤ 1) (length : ℕ) (y : ℝ) (hy : y ∈ I) :
    ∃ x ∈ I, (G^[length]) x = y + ((length * b : ℕ) : ℝ) := by
  induction length with
  | zero => exact ⟨y, hy, by simp⟩
  | succ length ih =>
    obtain ⟨w, hw, hw_eq⟩ := ih
    obtain ⟨x, hx, hx_eq⟩ := cover b hb w hw
    refine ⟨x, hx, ?_⟩
    rw [iterate_succ_apply, hx_eq]
    have h := iterate_translate hG length w (b : ℤ)
    rw [Int.cast_natCast] at h
    rw [h, hw_eq]
    push_cast
    ring

private def blockTime : ℕ → ℕ
  | 0 => 0
  | j + 1 => 4 * blockTime j + 4

private def blockShift : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockShift j + (blockTime (j + 1) - blockTime j) * (j % 2)

private theorem le_blockTime (j : ℕ) : j ≤ blockTime j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    simp only [blockTime]
    omega

private theorem blockShift_le (j : ℕ) : blockShift j ≤ blockTime j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases h with h | h <;> simp only [blockShift, h, Nat.mul_zero, Nat.add_zero,
      Nat.mul_one, blockTime] <;> omega

-- The compact constraints record a translated orbit at the end of each block.
private theorem realize_blocks {G : ℝ → ℝ} {u : ℝ} (hc : Continuous G)
    (hG : ∀ x, G (x + 1) = G x + 1)
    (cover : ∀ b : ℕ, b ≤ 1 → ∀ y ∈ Icc u (u + 1),
      ∃ x ∈ Icc u (u + 1), G x = y + (b : ℝ)) :
    ∃ x, ∀ j, (G^[blockTime j]) x - (blockShift j : ℝ) ∈ Icc u (u + 1) := by
  let I := Icc u (u + 1)
  let residual (j : ℕ) (x : ℝ) := (G^[blockTime j]) x - (blockShift j : ℝ)
  let K (j : ℕ) := {x : ℝ | ∀ i ≤ j, residual i x ∈ I}
  have step (j : ℕ) (x : ℝ) :
      residual (j + 1) x =
        (G^[blockTime (j + 1) - blockTime j]) (residual j x) -
          (((blockTime (j + 1) - blockTime j) * (j % 2) : ℕ) : ℝ) := by
    let length := blockTime (j + 1) - blockTime j
    have ht : length + blockTime j = blockTime (j + 1) := by
      dsimp [length]
      simp only [blockTime]
      omega
    have hshift := iterate_translate hG length (residual j x) (blockShift j : ℤ)
    simp only [Int.cast_natCast, residual, sub_add_cancel] at hshift
    change (G^[blockTime (j + 1)]) x - (blockShift (j + 1) : ℝ) =
      (G^[length]) (residual j x) - ((length * (j % 2) : ℕ) : ℝ)
    rw [← ht, iterate_add_apply, hshift, blockShift, Nat.cast_add]
    ring
  have reach (j : ℕ) : ∀ y ∈ I, ∃ x ∈ K j, residual j x = y := by
    induction j with
    | zero =>
      intro y hy
      refine ⟨y, ?_, by simp [residual, blockTime, blockShift]⟩
      intro i hi
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      simpa [this, residual, blockTime, blockShift] using hy
    | succ j ih =>
      intro y hy
      obtain ⟨w, hw, hw_eq⟩ :=
        cover_block hG cover (j % 2) (by omega) (blockTime (j + 1) - blockTime j) y hy
      obtain ⟨x, hx, hx_eq⟩ := ih w hw
      have finish : residual (j + 1) x = y := by
        rw [step, hx_eq, hw_eq, add_sub_cancel_right]
      refine ⟨x, ?_, finish⟩
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hi
      · rwa [finish]
      · exact hx i (Nat.le_of_lt_succ hi)
  have nonempty (j : ℕ) : (K j).Nonempty := by
    obtain ⟨x, hx, _⟩ := reach j u ⟨le_rfl, by linarith⟩
    exact ⟨x, hx⟩
  have closed (j : ℕ) : IsClosed (K j) := by
    have h (i : ℕ) : IsClosed (residual i ⁻¹' I) :=
      isClosed_Icc.preimage ((hc.iterate (blockTime i)).sub continuous_const)
    have he : K j = ⋂ i, ⋂ _ : i ≤ j, residual i ⁻¹' I := by
      ext x
      simp [K]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => h i
  have compact : IsCompact (K 0) := by
    apply isCompact_Icc.of_isClosed_subset (closed 0)
    intro x hx
    have h := hx 0 le_rfl
    simpa [I, residual, blockTime, blockShift] using h
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun j x hx i hi => hx i (Nat.le_succ_of_le hi)) nonempty compact closed
  exact ⟨x, fun j => (mem_iInter.mp hx j) j le_rfl⟩

private theorem divergence_from_blocks {G : ℝ → ℝ} {u x : ℝ}
    (h : ∀ j, (G^[blockTime j]) x - (blockShift j : ℝ) ∈ Icc u (u + 1)) :
    ¬ ∃ ρ : ℝ, Tendsto (average G x) atTop (𝓝 ρ) := by
  have lower (j : ℕ) : (blockShift j : ℝ) - 1 ≤ (G^[blockTime j]) x - x := by
    have hx : x ≤ u + 1 := by simpa [blockTime, blockShift] using (h 0).2
    linarith [(h j).1]
  have upper (j : ℕ) : (G^[blockTime j]) x - x ≤ (blockShift j : ℝ) + 1 := by
    have hx : u ≤ x := by simpa [blockTime, blockShift] using (h 0).1
    linarith [(h j).2]
  have small (j : ℕ) (hj : j % 2 = 0) : 4 * blockShift (j + 1) ≤ blockTime (j + 1) := by
    have hs := blockShift_le j
    simp only [blockShift, hj, Nat.mul_zero, Nat.add_zero, blockTime]
    omega
  have large (j : ℕ) (hj : j % 2 = 1) : 3 * blockTime (j + 1) ≤ 4 * blockShift (j + 1) := by
    simp only [blockShift, hj, Nat.mul_one, blockTime]
    omega
  have time_ge (j : ℕ) (hj : 8 ≤ j) : (8 : ℝ) ≤ blockTime j := by
    exact_mod_cast hj.trans (le_blockTime j)
  have low (i : ℕ) : average G x (blockTime (2 * i + 8 + 1)) ≤ 3 / 8 := by
    let j := 2 * i + 8
    have ht : (8 : ℝ) ≤ blockTime (j + 1) := time_ge _ (by dsimp [j]; omega)
    have hs : (4 : ℝ) * blockShift (j + 1) ≤ blockTime (j + 1) := by
      exact_mod_cast small j (by dsimp [j]; omega)
    apply (div_le_iff₀ (by linarith : 0 < (blockTime (j + 1) : ℝ))).mpr
    linarith [upper (j + 1)]
  have high (i : ℕ) : 5 / 8 ≤ average G x (blockTime (2 * i + 9 + 1)) := by
    let j := 2 * i + 9
    have ht : (8 : ℝ) ≤ blockTime (j + 1) := time_ge _ (by dsimp [j]; omega)
    have hs : (3 : ℝ) * blockTime (j + 1) ≤ 4 * blockShift (j + 1) := by
      exact_mod_cast large j (by dsimp [j]; omega)
    apply (le_div_iff₀ (by linarith : 0 < (blockTime (j + 1) : ℝ))).mpr
    linarith [lower (j + 1)]
  rintro ⟨ρ, hρ⟩
  have timeTends (offset : ℕ) : Tendsto (fun i : ℕ => blockTime (2 * i + offset + 1)) atTop atTop :=
    tendsto_atTop_mono (fun i => (show i ≤ 2 * i + offset + 1 by omega).trans (le_blockTime _))
      tendsto_id
  have hlow : ρ ≤ 3 / 8 := le_of_tendsto' (hρ.comp (timeTends 8)) low
  have hhigh : 5 / 8 ≤ ρ := ge_of_tendsto' (hρ.comp (timeTends 9)) high
  linarith

private theorem iterate_shifted_map {H : ℝ → ℝ}
    (hH : ∀ x, H (x + 1) = H x + 1) (k : ℤ) (x : ℝ) (n : ℕ) :
    ((fun y => H y + (k : ℝ))^[n]) x = (H^[n]) x + (n : ℝ) * (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    have h := translate_int hH ((H^[n]) x) ((n : ℤ) * k)
    push_cast at h ⊢
    rw [h]
    ring

private theorem general_result (F : ℝ → ℝ) (hc : Continuous F)
    (hF : ∀ x, F (x + 1) = F x + 1) (u v : ℝ)
    (huv : limsup (average F u) atTop < limsup (average F v) atTop) :
    ∃ z, ¬ ∃ ρ : ℝ, Tendsto (average F z) atTop (𝓝 ρ) := by
  obtain ⟨a, hua, hav⟩ := exists_between huv
  obtain ⟨b, hab, hbv⟩ := exists_between hav
  have lo := eventually_lt_of_limsup_lt hua (average_bounds hc hF u).1
  have hi := frequently_lt_of_lt_limsup (average_bounds hc hF v).2.isCoboundedUnder_le hbv
  obtain ⟨m, hm⟩ := eventually_atTop.mp lo
  obtain ⟨B, hB⟩ := exists_nat_gt (4 / (b - a))
  obtain ⟨N, hN, hhigh⟩ := frequently_atTop'.mp hi (max m B)
  have hNpos : 0 < N := by omega
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hBN : (B : ℝ) ≤ N := by exact_mod_cast (show B ≤ N by omega)
  have hgap : 4 < (N : ℝ) * (b - a) :=
    (div_lt_iff₀ (sub_pos.mpr hab)).mp (hB.trans_le hBN)
  have hlow := (div_lt_iff₀ hNreal).mp (hm N (by omega))
  have hhigh' := (lt_div_iff₀ hNreal).mp hhigh
  let H := F^[N]
  have hH (x : ℝ) : H (x + 1) = H x + 1 := by
    simpa using iterate_translate hF N x 1
  let i : ℤ := ⌊v - u⌋
  let w := v - (i : ℝ)
  have hi₀ : (i : ℝ) ≤ v - u := Int.floor_le (v - u)
  have hi₁ : v - u < (i : ℝ) + 1 := Int.lt_floor_add_one (v - u)
  have huw : u ≤ w := by dsimp [w]; linarith
  have hwu : w ≤ u + 1 := by dsimp [w]; linarith
  have hHw : H w = H v - (i : ℝ) := by
    simpa [H, w, sub_eq_add_neg] using iterate_translate hF N v (-i)
  have hwide : H u + 3 < H w := by
    change H u - u < a * (N : ℝ) at hlow
    change b * (N : ℝ) < H v - v at hhigh'
    have hd : H w - w = H v - v := by dsimp [w] at ⊢; rw [hHw]; ring
    linarith
  let k : ℤ := -⌈H u - u⌉
  let G := fun x => H x + (k : ℝ)
  have hGu : G u ≤ u := by
    have hceil := Int.le_ceil (H u - u)
    simp only [G, k, Int.cast_neg]
    linarith
  have hGw : u + 2 ≤ G w := by
    have hceil := Int.ceil_lt_add_one (H u - u)
    simp only [G, k, Int.cast_neg]
    linarith
  have hGc : Continuous G := (hc.iterate N).add continuous_const
  have hG (x : ℝ) : G (x + 1) = G x + 1 := by
    simp only [G, hH]
    ring
  have cover (b : ℕ) (hb : b ≤ 1) (y : ℝ) (hy : y ∈ Icc u (u + 1)) :
      ∃ x ∈ Icc u (u + 1), G x = y + (b : ℝ) := by
    have hb₀ : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hb₁ : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    have ht : y + (b : ℝ) ∈ Icc (G u) (G w) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc huw hGc.continuousOn ht
    exact ⟨z, ⟨hz.1, hz.2.trans hwu⟩, hz_eq⟩
  obtain ⟨z, hz⟩ := realize_blocks hGc hG cover
  refine ⟨z, ?_⟩
  rintro ⟨ρ, hρ⟩
  apply divergence_from_blocks hz
  have hmul : Tendsto (fun n : ℕ => N * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simpa using Nat.mul_le_mul_right n hNpos) tendsto_id
  have hlim : Tendsto (fun n => (N : ℝ) * average F z (N * n) + (k : ℝ)) atTop
      (𝓝 ((N : ℝ) * ρ + (k : ℝ))) :=
    (tendsto_const_nhds.mul (hρ.comp hmul)).add tendsto_const_nhds
  refine ⟨_, hlim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hiter : (G^[n]) z = (F^[N * n]) z + (n : ℝ) * (k : ℝ) := by
    simpa only [G, H, iterate_mul] using iterate_shifted_map hH k z n
  simp only [average, hiter, Nat.cast_mul]
  field_simp [hNreal.ne', hnreal]
  ring

end Mo373717Ours

theorem OMA.solution : type_of% @OMA.S_mo_373717.main := by
  intro f F hc _ hdeg ⟨a, b, hab, hcl⟩
  have hne : ∃ u v : ℝ, Filter.limsup (OMA.S_mo_373717.displacement F u) Filter.atTop <
      Filter.limsup (OMA.S_mo_373717.displacement F v) Filter.atTop := by
    by_contra hcon
    push_neg at hcon
    have hconst : ∀ x : ℝ, Filter.limsup (OMA.S_mo_373717.displacement F x) Filter.atTop =
        Filter.limsup (OMA.S_mo_373717.displacement F 0) Filter.atTop :=
      fun x => le_antisymm (hcon 0 x) (hcon x 0)
    have hrange : Set.range (fun x : ℝ => Filter.limsup (OMA.S_mo_373717.displacement F x) Filter.atTop) =
        {Filter.limsup (OMA.S_mo_373717.displacement F 0) Filter.atTop} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact hconst x
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hrange, closure_singleton] at hcl
    have ha : a ∈ ({Filter.limsup (OMA.S_mo_373717.displacement F 0) Filter.atTop} : Set ℝ) := by
      rw [hcl]; exact Set.left_mem_Icc.mpr hab.le
    have hb : b ∈ ({Filter.limsup (OMA.S_mo_373717.displacement F 0) Filter.atTop} : Set ℝ) := by
      rw [hcl]; exact Set.right_mem_Icc.mpr hab.le
    rw [Set.mem_singleton_iff] at ha hb
    linarith
  obtain ⟨u, v, huv⟩ := hne
  exact Mo373717Ours.general_result F hc hdeg u v huv
