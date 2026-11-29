import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
Use Mathlib's formalization of Behrend's 1946 lower bound on the interval of
length N. The cyclic size estimate is from PR 46526. Use the translate
averaging method discussed in Rexarrior's PR 42668 and apply the one-color
chart for a large-doubling set. The translate calculation follows PR 48519.
-/

open Finset Real

private lemma cyclic_lift {N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N)
    (hfree : ThreeAPFree (S : Set ℕ)) :
    ∃ T : Finset (ZMod (2*N+1)), ThreeAPFree (T : Set (ZMod (2*N+1))) ∧
      T.card = S.card := by
  let cast (a : ℕ) : ZMod (2*N+1) := a
  have bound {a : ℕ} (ha : a ∈ S) : a < N := mem_range.mp (hS ha)
  have inj {a b : ℕ} (ha : a < 2*N+1) (hb : b < 2*N+1)
      (he : cast a = cast b) : a = b := by
    simpa only [cast, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]
      using congrArg ZMod.val he
  refine ⟨S.image cast, ?_, card_image_of_injOn (fun a ha b hb he =>
    inj (by have := bound ha; omega) (by have := bound hb; omega) he)⟩
  intro a ha b hb c hc he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp ha)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hb)
  obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hc)
  have hx' := bound hx
  have hy' := bound hy
  have hz' := bound hz
  have he' : x + z = y + y := inj (by omega) (by omega)
    (by simpa only [cast, Nat.cast_add] using he)
  exact congrArg cast (hfree hx hy hz he')

private theorem cyclic_behrend :
    ∃ K : ℕ, ∀ N a : ℕ, 0 < N → a^4 ≤ N^3 →
      ∃ D : Finset (ZMod (2*N+1)), ThreeAPFree (D : Set (ZMod (2*N+1))) ∧
        a*(2*N+1)^2 ≤ K*N*D.card^2 := by
  let K := ⌈9 * exp 64⌉₊
  refine ⟨K, ?_⟩
  intro N a hN ha
  obtain ⟨S, hS, hCard, hFree⟩ := rothNumberNat_spec N
  obtain ⟨D, hD, hSize⟩ := cyclic_lift hS hFree
  refine ⟨D, hD, ?_⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := by positivity
  let u := √(log (N : ℝ))
  have hu : u ^ 2 = log (N : ℝ) := sq_sqrt (log_nonneg hN₁)
  have ha' : (a : ℝ)^4 ≤ (N : ℝ)^3 := by exact_mod_cast ha
  have ha₀ : (0 : ℝ) ≤ a := by positivity
  have hpow : (a : ℝ) ≤ (N : ℝ) ^ (3/4 : ℝ) := by
    have h := rpow_le_rpow (pow_nonneg ha₀ _) ha' (by norm_num : (0 : ℝ) ≤ 1/4)
    rw [← rpow_natCast_mul ha₀ 4, ← rpow_natCast_mul hN₀.le 3] at h
    simpa [div_eq_mul_inv] using h
  have hlarge : (a : ℝ) ≤ exp 64 * ((N : ℝ) * exp (-8*u)) :=
    hpow.trans (calc
      _ = exp (log (N : ℝ) * (3/4)) := rpow_def_of_pos hN₀ _
      _ ≤ exp (64 + (log (N : ℝ) + -8*u)) := exp_le_exp.mpr (by
        nlinarith only [sq_nonneg (u-16), hu])
      _ = _ := by rw [exp_add, exp_add, exp_log hN₀])
  have hBehrend : (N : ℝ) * exp (-4*u) ≤ (D.card : ℝ) := by
    rw [hSize, hCard]
    exact Behrend.roth_lower_bound
  have hSquare : (N : ℝ)^2 * exp (-8*u) ≤ (D.card : ℝ)^2 := by
    calc
      _ = ((N : ℝ) * exp (-4*u))^2 := by
        rw [mul_pow, pow_two (exp _), ← exp_add]
        congr 2
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hBehrend 2
  have hK : 9 * exp 64 ≤ (K : ℝ) := Nat.le_ceil _
  have hResult : (a : ℝ) * (2*(N : ℝ)+1)^2 ≤ (K : ℝ) * N * (D.card : ℝ)^2 := by
    calc
      _ ≤ (a : ℝ) * (3*(N : ℝ))^2 := by gcongr; linarith only [hN₁]
      _ ≤ (exp 64 * ((N : ℝ) * exp (-8*u))) * (3*(N : ℝ))^2 := by gcongr
      _ = (9 * exp 64) * (N : ℝ) * ((N : ℝ)^2 * exp (-8*u)) := by ring
      _ ≤ (9 * exp 64) * (N : ℝ) * (D.card : ℝ)^2 := by gcongr
      _ ≤ _ := by gcongr
  exact_mod_cast hResult

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H2 := by
  classical
  obtain ⟨K, hk⟩ := cyclic_behrend
  refine ⟨2*K, ?_⟩
  intro N A hN hA _ _ hT _ _ hdouble
  let W := 2*N
  have hW : 0 < W := by dsimp [W]; omega
  have hAne : A.Nonempty := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.nonempty_of_lt_ap3_card (N := N) (by omega)
  have hAcard : A.card ≤ W := (by simpa using card_le_card hA : A.card ≤ N).trans (by dsimp [W]; omega)
  have hsumset : (A ×ˢ A).image (fun p => p.1+p.2) ⊆ Icc 1 W := by
    intro s hs
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨_, hxN⟩ := mem_Icc.mp (hA hx)
    obtain ⟨_, hyN⟩ := mem_Icc.mp (hA hy)
    exact mem_Icc.mpr ⟨by omega, by dsimp [W]; omega⟩
  have hsumcard : ((A ×ˢ A).image (fun p => p.1+p.2)).card ≤ W := by
    simpa using card_le_card hsumset
  have ha3 : A.card^3 ≤ W^2 := hdouble.le.trans (Nat.pow_le_pow_left hsumcard 2)
  have ha4 : A.card^4 ≤ W^3 := by
    rw [pow_succ, pow_succ W 2]
    exact Nat.mul_le_mul ha3 hAcard
  obtain ⟨D, hD, hd⟩ := hk W A.card hW ha4
  let m := 2*W+1
  have hm : N < m := by dsimp [m, W]; omega
  letI : NeZero m := ⟨by omega⟩
  let piece (g : ZMod m) := A.filter (fun (x : ℕ) => (x : ZMod m) + g ∈ D)
  have count (x : ℕ) : (∑ g : ZMod m, if (x : ZMod m) + g ∈ D then (1 : ℕ) else 0) =
      D.card := by
    calc
      _ = ∑ g : ZMod m, if g ∈ D then (1 : ℕ) else 0 :=
        Equiv.sum_comp (Equiv.addLeft (x : ZMod m)) _
      _ = _ := by rw [← card_filter]; simp
  have mass : (∑ g : ZMod m, (piece g).card) = A.card * D.card := by
    simp only [piece, card_filter]
    rw [sum_comm]
    simp [count]
  obtain ⟨g, _, hg⟩ := exists_max_image univ (fun g : ZMod m => (piece g).card)
    ⟨0, mem_univ _⟩
  let B := piece g
  have hBA : B ⊆ A := filter_subset _ _
  have hmean : A.card * D.card ≤ m * B.card := by
    rw [← mass]
    calc
      _ ≤ ∑ _g : ZMod m, B.card := sum_le_sum hg
      _ = _ := by simp [ZMod.card, Nat.mul_comm]
  have hcubic : A.card^3 ≤ K*W*B.card^2 := by
    refine Nat.le_of_mul_le_mul_left (c := m^2) ?_ (by positivity)
    calc
      _ = A.card^2 * (A.card*m^2) := by ring
      _ ≤ A.card^2 * (K*W*D.card^2) := Nat.mul_le_mul_left _ hd
      _ = K*W*(A.card*D.card)^2 := by ring
      _ ≤ K*W*(m*B.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmean 2)
      _ = _ := by ring
  have hB : B.Nonempty := by
    by_contra h
    have hz : B.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    have hzero : A.card^3 ≤ 0 := hcubic.trans_eq (by simp [hz])
    exact (not_lt_of_ge hzero) (pow_pos (card_pos.mpr hAne) 3)
  refine ⟨B,hBA,hB,1,fun _ => 0,∅,?_,?_⟩
  · intro a d hpos ha hb hc _ _
    exfalso
    have hin {x : ℕ} (hx : x ∈ B) : (x : ZMod m) + g ∈ D := (mem_filter.mp hx).2
    have u {x : ℕ} (hx : x ∈ B) : x < m := (mem_Icc.mp (hA (hBA hx))).2.trans_lt hm
    have hm' : ((a : ZMod m) + g) + (((a+2*d : ℕ) : ZMod m) + g) =
        (((a+d : ℕ) : ZMod m) + g) + (((a+d : ℕ) : ZMod m) + g) := by push_cast; ring
    have heq := congrArg ZMod.val (add_right_cancel (hD (hin ha) (hin hb) (hin hc) hm'))
    rw [ZMod.val_natCast_of_lt (u ha), ZMod.val_natCast_of_lt (u hb)] at heq
    omega
  · simp only [one_pow,mul_one,card_empty,add_zero]
    calc
      _ ≤ (K*W*B.card^2)*B.card := Nat.mul_le_mul_right _ hcubic
      _ = _ := by dsimp [W]; ring
