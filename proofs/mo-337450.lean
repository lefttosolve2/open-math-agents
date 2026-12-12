import OMAStatements.S_mo_337450
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_337450

lemma x1_pair_add {d : ℕ} (m m' v : Fin d → ℤ) :
    pairing (fun i => m i + m' i) v = pairing m v + pairing m' v := by
  unfold pairing
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma x1_pair_sub {d : ℕ} (m m' v : Fin d → ℤ) :
    pairing (fun i => m i - m' i) v = pairing m v - pairing m' v := by
  unfold pairing
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma x1_pair_smul {d : ℕ} (m v : Fin d → ℤ) (s : ℤ) :
    pairing (fun i => s * m i) v = s * pairing m v := by
  unfold pairing
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma x1_pair_neg {d : ℕ} (m v : Fin d → ℤ) :
    pairing (fun i => -m i) v = -pairing m v := by
  unfold pairing
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma x1_part1a {d k : ℕ} (v : Fin k → (Fin d → ℤ)) (w : Fin k → ℕ) (m : Fin d → ℤ)
    (h : InDualMonoid v m) :
    0 ≤ pairing m (fun i => ∑ j : Fin k, (w j : ℤ) * v j i) := by
  have e : pairing m (fun i => ∑ j : Fin k, (w j : ℤ) * v j i) =
      ∑ j : Fin k, (w j : ℤ) * pairing m (v j) := by
    unfold pairing
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (h j)

lemma x1_part1b {d k₁ k₂ : ℕ} (v₁ : Fin k₁ → (Fin d → ℤ)) (v₂ : Fin k₂ → (Fin d → ℤ))
    (m₀ : Fin d → ℤ) (h₁ : InDualMonoid v₁ m₀) (h₂ : InDualMonoid v₂ (fun i => -m₀ i))
    (m : Fin d → ℤ) (s : ℕ) (hm : InDualMonoid v₁ m) (j₁ : Fin k₁) (j₂ : Fin k₂)
    (hv : v₁ j₁ = v₂ j₂) :
    0 ≤ pairing (fun i => m i - (s : ℤ) * m₀ i) (v₁ j₁) := by
  have a1 := h₁ j₁
  have a2 := h₂ j₂
  rw [x1_pair_neg, ← hv] at a2
  have a3 := hm j₁
  rw [x1_pair_sub m (fun i => (s : ℤ) * m₀ i), x1_pair_smul]
  have : pairing m₀ (v₁ j₁) = 0 := by omega
  rw [this]
  omega

section fan

variable {d r c : ℕ} (F : SmoothFan d r c)

lemma x1_2a {K : Type*} [Field K] (u₁ u₂ : Fin c → Fin c → K)
    (g₁ g₂ : Fin c → Fin c → (Fin d → ℤ)) (h₁ : IsPicCocycle F u₁ g₁)
    (h₂ : IsPicCocycle F u₂ g₂) :
    PicCohomologous F u₁ g₁ u₂ g₂ ↔ g₂ = g₁ := by
  constructor
  · rintro ⟨-, -, -, -, -, hg⟩
    exact hg
  · intro hg
    let σ₀ : Fin c := ⟨0, F.nonempty_cones⟩
    refine ⟨h₁, h₂, fun τ => u₂ σ₀ τ * (u₁ σ₀ τ)⁻¹, fun τ => ?_, fun σ τ => ?_, hg⟩
    · exact mul_ne_zero (h₂.1.1 _ _) (inv_ne_zero (h₁.1.1 _ _))
    · have e1 := h₁.1.2 σ₀ σ τ
      have e2 := h₂.1.2 σ₀ σ τ
      have n1 := h₁.1.1 σ₀ σ
      have n2 := h₂.1.1 σ₀ σ
      have n3 := h₁.1.1 σ τ
      show u₂ σ τ = (u₂ σ₀ σ * (u₁ σ₀ σ)⁻¹)⁻¹ * (u₂ σ₀ τ * (u₁ σ₀ τ)⁻¹) * u₁ σ τ
      rw [← e1, ← e2]
      field_simp

lemma x1_2b {K : Type*} [Field K] (g : Fin c → Fin c → (Fin d → ℤ))
    (hg : IsMonomialCocycle F g) : ∃ u : Fin c → Fin c → K, IsPicCocycle F u g :=
  ⟨fun _ _ => 1, ⟨fun _ _ => one_ne_zero, fun _ _ _ => mul_one 1⟩, hg⟩

lemma x1_2c1 (a : Fin r → ℤ) : ∃! g : Fin c → Fin c → (Fin d → ℤ),
    AssociatedCocycle F a g ∧ IsMonomialCocycle F g := by
  have hex := fun σ => (F.smooth_basis σ a).exists
  choose mf hmf using hex
  refine ⟨fun σ τ i => mf τ i - mf σ i, ⟨⟨mf, hmf, fun _ _ _ => rfl⟩, ?_, ?_⟩, ?_⟩
  · intro σ τ ρ hσ hτ
    rw [x1_pair_sub, hmf τ ρ hτ, hmf σ ρ hσ, sub_self]
  · intro σ τ ω i
    ring
  · rintro g' ⟨⟨m', hm', hg'⟩, -⟩
    funext σ τ i
    rw [hg' σ τ i]
    have e1 := (F.smooth_basis σ a).unique (hm' σ) (hmf σ)
    have e2 := (F.smooth_basis τ a).unique (hm' τ) (hmf τ)
    rw [e1, e2]

lemma x1_2c2 (a₁ a₂ : Fin r → ℤ) (g₁ g₂ : Fin c → Fin c → (Fin d → ℤ))
    (h₁ : AssociatedCocycle F a₁ g₁) (h₂ : AssociatedCocycle F a₂ g₂) :
    AssociatedCocycle F (fun ρ => a₁ ρ + a₂ ρ) (fun σ τ i => g₁ σ τ i + g₂ σ τ i) := by
  obtain ⟨m₁, hm₁, hg₁⟩ := h₁
  obtain ⟨m₂, hm₂, hg₂⟩ := h₂
  refine ⟨fun σ i => m₁ σ i + m₂ σ i, fun σ ρ hρ => ?_, fun σ τ i => ?_⟩
  · rw [x1_pair_add, hm₁ σ ρ hρ, hm₂ σ ρ hρ]
  · show g₁ σ τ i + g₂ σ τ i = (m₁ τ i + m₂ τ i) - (m₁ σ i + m₂ σ i)
    rw [hg₁, hg₂]
    ring

lemma x1_2c3 (g : Fin c → Fin c → (Fin d → ℤ)) (hg : IsMonomialCocycle F g) :
    ∃ a : Fin r → ℤ, AssociatedCocycle F a g := by
  let σ₀ : Fin c := ⟨0, F.nonempty_cones⟩
  have hcov := F.ray_covered
  choose cv hcv using hcov
  have hgm : ∀ σ τ, g σ τ = fun i => g σ₀ τ i - g σ₀ σ i := by
    intro σ τ
    funext i
    have := hg.2 σ₀ σ τ i
    omega
  refine ⟨fun ρ => pairing (g σ₀ (cv ρ)) (F.ray ρ), fun σ => g σ₀ σ, fun σ ρ hρ => ?_,
    fun σ τ i => by rw [hgm σ τ]⟩
  have h0 := hg.1 σ (cv ρ) ρ hρ (hcv ρ)
  rw [hgm, x1_pair_sub] at h0
  simp only
  omega

lemma x1_2c4 (a : Fin r → ℤ) :
    AssociatedCocycle F a (fun _ _ _ => 0) ↔ ∃ m : Fin d → ℤ, divMap F m = a := by
  constructor
  · rintro ⟨m, hm, hg⟩
    let σ₀ : Fin c := ⟨0, F.nonempty_cones⟩
    refine ⟨m σ₀, funext fun ρ => ?_⟩
    obtain ⟨σ, hσ⟩ := F.ray_covered ρ
    have : m σ = m σ₀ := funext fun i => by have := hg σ₀ σ i; simp only at this; omega
    rw [divMap, ← this, hm σ ρ hσ]
  · rintro ⟨m, hm⟩
    refine ⟨fun _ => m, fun σ ρ _ => ?_, fun σ τ i => by simp⟩
    rw [← hm]
    rfl

end fan

-- projective space

lemma x1_pp_last (n : ℕ) (m : Fin n → ℤ) :
    pairing m (projSpaceRay n (Fin.last n)) = -∑ i, m i := by
  unfold pairing projSpaceRay
  simp

lemma x1_pp_cs (n : ℕ) (m : Fin n → ℤ) (j : Fin n) :
    pairing m (projSpaceRay n j.castSucc) = m j := by
  unfold pairing projSpaceRay
  have hj : (j : ℕ) ≠ n := j.isLt.ne
  simp only [Fin.val_castSucc, hj, if_false]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have : b.1 ≠ j.1 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma x1_pn_basis (n : ℕ) (σ : Fin (n + 1)) (a : Fin (n + 1) → ℤ) :
    ∃! m : Fin n → ℤ, ∀ ρ : Fin (n + 1), ρ ∈ projSpaceConeRays n σ →
      pairing m (projSpaceRay n ρ) = a ρ := by
  simp only [projSpaceConeRays, Finset.mem_erase, Finset.mem_univ, and_true]
  induction σ using Fin.lastCases with
  | last =>
    refine ⟨fun i => a i.castSucc, fun ρ hρ => ?_, fun m' hm' => ?_⟩
    · induction ρ using Fin.lastCases with
      | last => exact absurd rfl hρ
      | cast i => rw [x1_pp_cs]
    · funext i
      rw [← hm' i.castSucc (Fin.castSucc_ne_last i), x1_pp_cs]
  | cast j =>
    refine ⟨fun i => a i.castSucc +
      (if i = j then -a (Fin.last n) - ∑ i' : Fin n, a i'.castSucc else 0), fun ρ hρ => ?_,
      fun m' hm' => ?_⟩
    · induction ρ using Fin.lastCases with
      | last =>
        rw [x1_pp_last, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      | cast i =>
        rw [x1_pp_cs]
        have : i ≠ j := fun h => hρ (by rw [h])
        simp [this]
    · have hl := hm' (Fin.last n) (Fin.castSucc_ne_last j).symm
      rw [x1_pp_last] at hl
      have hi : ∀ i, i ≠ j → m' i = a i.castSucc := by
        intro i hij
        rw [← hm' i.castSucc (fun h => hij (Fin.castSucc_injective _ h)), x1_pp_cs]
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hl
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have : ∑ x ∈ Finset.univ.erase i, m' x = ∑ x ∈ Finset.univ.erase i, a x.castSucc :=
          Finset.sum_congr rfl fun x hx => hi x (Finset.ne_of_mem_erase hx)
        rw [this] at hl
        omega
      · rw [hi i hij]
        simp [hij]

def x1PFan (n : ℕ) (hn : 1 ≤ n) : SmoothFan n (n + 1) (n + 1) where
  ray := projSpaceRay n
  coneRays := projSpaceConeRays n
  nonempty_cones := Nat.succ_pos n
  ray_covered ρ := by
    by_cases h : ρ = 0
    · refine ⟨1, ?_⟩
      simp only [projSpaceConeRays, Finset.mem_erase, Finset.mem_univ, and_true, h]
      intro h'
      have := congrArg Fin.val h'
      simp at this
      omega
    · exact ⟨0, by simp [projSpaceConeRays, h]⟩
  smooth_basis σ a := x1_pn_basis n σ a

lemma x1_part3a (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : SmoothFan n (n + 1) (n + 1),
        F.ray = projSpaceRay n ∧ F.coneRays = projSpaceConeRays n ∧
        Function.Injective (divMap F) ∧
        (∀ a : Fin (n + 1) → ℤ,
          ((∑ ρ : Fin (n + 1), a ρ) = 0 ↔ ∃ m : Fin n → ℤ, divMap F m = a)) ∧
        (∀ k : ℤ, ∃ a : Fin (n + 1) → ℤ, (∑ ρ : Fin (n + 1), a ρ) = k) := by
  refine ⟨x1PFan n hn, rfl, rfl, ?_, ?_, ?_⟩
  · intro m m' h
    funext i
    have := congrFun h i.castSucc
    simp only [divMap, x1PFan, x1_pp_cs] at this
    exact this
  · intro a
    rw [Fin.sum_univ_castSucc]
    constructor
    · intro h
      refine ⟨fun i => a i.castSucc, funext fun ρ => ?_⟩
      induction ρ using Fin.lastCases with
      | last =>
        simp only [divMap, x1PFan, x1_pp_last]
        omega
      | cast i => simp only [divMap, x1PFan, x1_pp_cs]
    · rintro ⟨m, rfl⟩
      simp only [divMap, x1PFan, x1_pp_last, x1_pp_cs]
      ring
  · intro k
    refine ⟨fun ρ => if ρ = 0 then k else 0, ?_⟩
    simp

-- Hirzebruch

lemma x1_pair2 (m v : Fin 2 → ℤ) : pairing m v = m 0 * v 0 + m 1 * v 1 := by
  unfold pairing
  rw [Fin.sum_univ_two]

lemma x1_h0 (r : ℤ) (m : Fin 2 → ℤ) : pairing m (hirzebruchRay r 0) = m 0 := by
  rw [x1_pair2]; simp [hirzebruchRay]
lemma x1_h1 (r : ℤ) (m : Fin 2 → ℤ) : pairing m (hirzebruchRay r 1) = m 1 := by
  rw [x1_pair2]; simp [hirzebruchRay]
lemma x1_h2 (r : ℤ) (m : Fin 2 → ℤ) : pairing m (hirzebruchRay r 2) = -m 0 + r * m 1 := by
  rw [x1_pair2]; simp [hirzebruchRay]; ring
lemma x1_h3 (r : ℤ) (m : Fin 2 → ℤ) : pairing m (hirzebruchRay r 3) = -m 1 := by
  rw [x1_pair2]; simp [hirzebruchRay]

lemma x1_hb (r : ℤ) (σ : Fin 4) (a : Fin 4 → ℤ) :
    ∃! m : Fin 2 → ℤ, ∀ ρ : Fin 4, ρ ∈ hirzebruchConeRays σ →
      pairing m (hirzebruchRay r ρ) = a ρ := by
  fin_cases σ
  · refine ⟨![a 0, a 1], fun ρ hρ => ?_, fun m' hm' => ?_⟩
    · simp only [hirzebruchConeRays, Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl
      · rw [x1_h0]; simp
      · rw [x1_h1]; simp
    · have e0 := hm' 0 (by simp [hirzebruchConeRays])
      have e1 := hm' 1 (by simp [hirzebruchConeRays])
      rw [x1_h0] at e0
      rw [x1_h1] at e1
      funext i; fin_cases i <;> simp [e0, e1]
  · refine ⟨![r * a 1 - a 2, a 1], fun ρ hρ => ?_, fun m' hm' => ?_⟩
    · simp only [hirzebruchConeRays, Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl
      · rw [x1_h1]; simp
      · rw [x1_h2]; simp
    · have e1 := hm' 1 (by simp [hirzebruchConeRays])
      have e2 := hm' 2 (by simp [hirzebruchConeRays])
      rw [x1_h1] at e1
      rw [x1_h2] at e2
      funext i; fin_cases i
      · simp; rw [← e1]; linarith
      · simp [e1]
  · refine ⟨![-r * a 3 - a 2, -a 3], fun ρ hρ => ?_, fun m' hm' => ?_⟩
    · simp only [hirzebruchConeRays, Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl
      · rw [x1_h2]; simp
      · rw [x1_h3]; simp
    · have e2 := hm' 2 (by simp [hirzebruchConeRays])
      have e3 := hm' 3 (by simp [hirzebruchConeRays])
      rw [x1_h2] at e2
      rw [x1_h3] at e3
      funext i; fin_cases i
      · simp; rw [← e3]; linarith
      · simp; linarith
  · refine ⟨![a 0, -a 3], fun ρ hρ => ?_, fun m' hm' => ?_⟩
    · simp only [hirzebruchConeRays, Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl
      · rw [x1_h3]; simp
      · rw [x1_h0]; simp
    · have e3 := hm' 3 (by simp [hirzebruchConeRays])
      have e0 := hm' 0 (by simp [hirzebruchConeRays])
      rw [x1_h3] at e3
      rw [x1_h0] at e0
      funext i; fin_cases i
      · simp [e0]
      · simp; linarith

def x1HFan (r : ℤ) : SmoothFan 2 4 4 where
  ray := hirzebruchRay r
  coneRays := hirzebruchConeRays
  nonempty_cones := by norm_num
  ray_covered ρ := by
    fin_cases ρ
    · exact ⟨0, by simp [hirzebruchConeRays]⟩
    · exact ⟨0, by simp [hirzebruchConeRays]⟩
    · exact ⟨1, by simp [hirzebruchConeRays]⟩
    · exact ⟨2, by simp [hirzebruchConeRays]⟩
  smooth_basis σ a := x1_hb r σ a

lemma x1_part3b (r : ℤ) :
    ∃ F : SmoothFan 2 4 4,
        F.ray = hirzebruchRay r ∧ F.coneRays = hirzebruchConeRays ∧
        Function.Injective (divMap F) ∧
        (∀ a : Fin 4 → ℤ,
          ((a 0 + a 2 - r * a 1 = 0 ∧ a 1 + a 3 = 0) ↔ ∃ m : Fin 2 → ℤ, divMap F m = a)) ∧
        (∀ x y : ℤ, ∃ a : Fin 4 → ℤ, a 0 + a 2 - r * a 1 = x ∧ a 1 + a 3 = y) := by
  refine ⟨x1HFan r, rfl, rfl, ?_, ?_, ?_⟩
  · intro m m' h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [divMap, x1HFan, x1_h0, x1_h1] at h0 h1
    funext i; fin_cases i
    · exact h0
    · exact h1
  · intro a
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨![a 0, a 1], funext fun ρ => ?_⟩
      fin_cases ρ
      · simp [divMap, x1HFan, x1_h0]
      · simp [divMap, x1HFan, x1_h1]
      · simp [divMap, x1HFan, x1_h2]; linarith
      · simp [divMap, x1HFan, x1_h3]; linarith
    · rintro ⟨m, rfl⟩
      simp only [divMap, x1HFan, x1_h0, x1_h1, x1_h2, x1_h3]
      constructor <;> ring
  · intro x y
    exact ⟨![x, 0, 0, y], by simp, by simp⟩

theorem x1_all : type_of% @OMA.S_mo_337450.main := by
  refine ⟨⟨fun v w m h => x1_part1a v w m h,
    fun v₁ v₂ m₀ h₁ h₂ m s hm j₁ j₂ hv => x1_part1b v₁ v₂ m₀ h₁ h₂ m s hm j₁ j₂ hv⟩,
    fun F => ⟨fun u₁ u₂ g₁ g₂ h₁ h₂ => x1_2a F u₁ u₂ g₁ g₂ h₁ h₂, fun g hg => x1_2b F g hg,
      fun a => x1_2c1 F a, fun a₁ a₂ g₁ g₂ h₁ h₂ => x1_2c2 F a₁ a₂ g₁ g₂ h₁ h₂,
      fun g hg => x1_2c3 F g hg, fun a => x1_2c4 F a⟩,
    ⟨x1_part3a, x1_part3b⟩⟩

end OMA.S_mo_337450

theorem OMA.solution : type_of% @OMA.S_mo_337450.main := OMA.S_mo_337450.x1_all
