import OMAStatements.S_mo_193845
import Mathlib
namespace OMA.S_mo_193845

theorem comm_one_iff {G : Type} [Group G] (u v : G) : comm u v = 1 ↔ Commute u v := by
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_def]; rfl

theorem Y_forward {G : Type} [Group G] (x y a b c d τ σ : G)
    (H : SatisfiesYRelators x y a b c d τ σ) :
    x = 1 ∧ y = 1 ∧ τ = 1 ∧ σ = 1 ∧
      a * b = b * a ∧ a * c = c * a ∧ a * d = d * a ∧
      b * c = c * b ∧ b * d = d * b ∧ c * d = d * c := by
  obtain ⟨h1, h2, hac, had, hbc, hbd, h7, h8, hτ, hσ⟩ := H
  subst hτ hσ
  rw [comm_one_iff] at hac had hbc hbd
  obtain ⟨K, hK⟩ : ∃ K, K = comm a b := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = comm c d := ⟨_, rfl⟩
  rw [← hK] at h7 h8
  rw [← hL] at h7
  have hKc : Commute K c := by
    rw [hK]; unfold comm
    exact ((hac.mul_left hbc).mul_left hac.inv_left).mul_left hbc.inv_left
  have hKd : Commute K d := by
    rw [hK]; unfold comm
    exact ((had.mul_left hbd).mul_left had.inv_left).mul_left hbd.inv_left
  have hKL : Commute K L := by
    rw [hL]; unfold comm
    exact ((hKc.mul_right hKd).mul_right hKc.inv_right).mul_right hKd.inv_right
  have hy : y = K := by
    calc y = (1⁻¹ * y * K * 1 * (K * K)⁻¹) * K := by group
      _ = K := by rw [h8, one_mul]
  have hx : x = L * K⁻¹ := by
    calc x = (1⁻¹ * x * K * 1 * L⁻¹) * L * K⁻¹ := by group
      _ = L * K⁻¹ := by rw [h7, one_mul]
  have hxy : Commute x y := by
    rw [hx, hy]; exact hKL.symm.mul_left (Commute.refl K).inv_left
  have e1 : x * (y * y) = 1 := by
    calc x * (y * y) = x * x * (x⁻¹ * y) * y := by group
      _ = x * x * (y * x⁻¹) * y := by rw [(hxy.symm.inv_right).eq]
      _ = 1 := by rw [← h1]; group
  have e2 : x * x * (y * y * y) = 1 := by
    have hy4 : Commute (y * y * y * y) x :=
      ((hxy.symm.mul_left hxy.symm).mul_left hxy.symm).mul_left hxy.symm
    calc x * x * (y * y * y) = x * (x * (y * y * y * y)) * y⁻¹ := by group
      _ = x * ((y * y * y * y) * x) * y⁻¹ := by rw [hy4.eq]
      _ = 1 := by rw [← h2]; group
  have hx' : x = y⁻¹ * y⁻¹ := by
    have := eq_inv_of_mul_eq_one_left e1
    rw [this]; group
  have hy1 : y = 1 := by
    rw [hx'] at e2
    calc y = (y⁻¹ * y⁻¹ * (y⁻¹ * y⁻¹) * (y * y * y))⁻¹ := by group
      _ = 1 := by rw [e2, inv_one]
  have hx1 : x = 1 := by rw [hx', hy1]; group
  have hK1 : K = 1 := by rw [← hy, hy1]
  have hL1 : L = 1 := by
    have : L = x * K := by rw [hx]; group
    rw [this, hx1, hK1, one_mul]
  rw [hK, comm_one_iff] at hK1
  rw [hL, comm_one_iff] at hL1
  exact ⟨hx1, hy1, rfl, rfl, hK1.eq, hac.eq, had.eq, hbc.eq, hbd.eq, hL1.eq⟩

end OMA.S_mo_193845

open OMA.S_mo_193845 in
/-- Finite computations in SL2(F5) by decide; the relator groups collapse since x and y commute (being built from commuting commutators) and the abelianised relation matrix [[1,2],[2,3]] is unimodular; the remaining parts are explicit integer linear algebra and a pigeonhole argument for infinite order. -/
theorem OMA.solution : type_of% @OMA.S_mo_193845.main := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩,
    ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro w
    refine ⟨fun i => if i.val = 0 then -3 * w ⟨0, by decide⟩ + 2 * w ⟨1, by decide⟩
      else 2 * w ⟨0, by decide⟩ - w ⟨1, by decide⟩, ?_⟩
    funext i
    fin_cases i <;> simp [expSumP] <;> ring
  · intro c₁ c₂ h
    have h0 := congrFun h ⟨0, by decide⟩
    have h1 := congrFun h ⟨1, by decide⟩
    simp only [expSumP] at h0 h1
    funext i
    fin_cases i
    · show c₁ ⟨0, _⟩ = c₂ ⟨0, _⟩; omega
    · show c₁ ⟨1, _⟩ = c₂ ⟨1, _⟩; omega
  · intro G _ x y a b c d τ σ
    have back : ∀ (hab : a * b = b * a) (hac : a * c = c * a) (had : a * d = d * a)
        (hbc : b * c = c * b) (hbd : b * d = d * b) (hcd : c * d = d * c),
        SatisfiesYRelators (1 : G) 1 a b c d 1 1 := by
      intro hab hac had hbc hbd hcd
      have k : ∀ u v : G, u * v = v * u → OMA.S_mo_193845.comm u v = 1 := by
        intro u v h; unfold OMA.S_mo_193845.comm; rw [h]; group
      refine ⟨by group, by group, k _ _ hac, k _ _ had, k _ _ hbc, k _ _ hbd, ?_, ?_, rfl, rfl⟩
      · rw [k _ _ hab, k _ _ hcd]; group
      · rw [k _ _ hab]; group
    constructor
    · constructor
      · exact Y_forward x y a b c d τ σ
      · rintro ⟨rfl, rfl, rfl, rfl, hab, hac, had, hbc, hbd, hcd⟩
        exact back hab hac had hbc hbd hcd
    · constructor
      · rintro ⟨H, ha, hb, hc, hd⟩
        obtain ⟨hx, hy, hτ, hσ, -⟩ := Y_forward x y a b c d τ σ H
        exact ⟨hx, hy, ha, hb, hc, hd, hτ, hσ⟩
      · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨back (by group) (by group) (by group) (by group) (by group) (by group),
          rfl, rfl, rfl, rfl⟩
  · intro G _ h hinf f ⟨supp, hsupp⟩ hf g
    by_contra hg
    have key : ∀ n : ℕ, f (g * h⁻¹ ^ n) = f g := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, hf, ih]
    have hinj : Function.Injective (fun n : ℕ => h⁻¹ ^ n) := by
      apply injective_pow_iff_not_isOfFinOrder.2
      rw [isOfFinOrder_inv_iff, isOfFinOrder_iff_pow_eq_one]
      rintro ⟨n, hn, hn1⟩
      exact hinf n hn hn1
    have hφ : Function.Injective (fun n : ℕ => g * h⁻¹ ^ n) :=
      (mul_right_injective g).comp hinj
    have hfin : (Set.range (fun n : ℕ => g * h⁻¹ ^ n)).Finite := by
      apply (List.finite_toSet supp).subset
      rintro _ ⟨n, rfl⟩
      exact hsupp _ (by rw [key]; exact hg)
    exact Set.infinite_range_of_injective hφ hfin
  · intro M _ c₁ c₂ h1 h2
    have e : c₂ = (c₁ + (c₂ + c₂)) + (c₁ + (c₂ + c₂)) - ((c₁ + c₁) + (c₂ + c₂ + c₂)) := by abel
    rw [h1, h2] at e
    simp at e
    refine ⟨?_, e⟩
    rw [e] at h1; simpa using h1
  · intro u₁ u₂ h
    funext i
    have := congrFun h ⟨i.val, by omega⟩
    fin_cases i <;> simpa [kerYParam] using this
  · intro v
    constructor
    · intro h
      have h0 := h ⟨0, by decide⟩
      have h1 := h ⟨1, by decide⟩
      have h6 := h ⟨6, by decide⟩
      have h7 := h ⟨7, by decide⟩
      simp [bdY] at h0 h1 h6 h7
      refine ⟨fun i => v ⟨i.val, by omega⟩, funext fun j => ?_⟩
      fin_cases j <;> simp [kerYParam] <;> omega
    · rintro ⟨u, rfl⟩ i
      fin_cases i <;> simp [bdY, kerYParam] <;> ring
  · intro v h
    have h6 := h ⟨6, by decide⟩
    have h7 := h ⟨7, by decide⟩
    simp only [bdY] at h6 h7
    exact ⟨h6, h7⟩
  · intro w
    refine ⟨fun j => if j.val = 6 then w ⟨0, by decide⟩ else if j.val = 7 then w ⟨1, by decide⟩
      else if j.val = 8 then w ⟨6, by decide⟩ else if j.val = 9 then w ⟨7, by decide⟩
      else if j.val = 10 then w ⟨2, by decide⟩ else if j.val = 11 then w ⟨3, by decide⟩
      else if j.val = 12 then w ⟨4, by decide⟩ else if j.val = 13 then w ⟨5, by decide⟩
      else 0, ?_⟩
    funext i
    fin_cases i <;> simp [bdZ]
  · intro u₁ u₂ h
    funext i
    have := congrFun h ⟨i.val, by omega⟩
    fin_cases i <;> simpa [kerZParam] using this
  · intro v
    constructor
    · intro h
      have h0 := h ⟨0, by decide⟩
      have h1 := h ⟨1, by decide⟩
      have h2 := h ⟨2, by decide⟩
      have h3 := h ⟨3, by decide⟩
      have h4 := h ⟨4, by decide⟩
      have h5 := h ⟨5, by decide⟩
      have h6 := h ⟨6, by decide⟩
      have h7 := h ⟨7, by decide⟩
      simp [bdZ] at h0 h1 h2 h3 h4 h5 h6 h7
      refine ⟨fun i => v ⟨i.val, by omega⟩, funext fun j => ?_⟩
      fin_cases j <;> simp [kerZParam] <;> omega
    · rintro ⟨u, rfl⟩ i
      fin_cases i <;> simp [bdZ, kerZParam] <;> ring
  · refine ⟨kerZParam (fun _ => 1), by decide, fun h => ?_⟩
    exact absurd (congrFun h ⟨0, by decide⟩) (by decide)
  · intro P₂ H₂ P₃ H₃ _ _ _ h₂ h₃ g_pi g_H h30 hinj hg0 hcomm hpi α
    apply hinj
    rw [hcomm, hpi, h30, hg0]
  · intro m n bd hlin r₀ a₀ w he hw
    refine ⟨fun j => (if j = r₀ then 1 else 0) - 2 * w j, fun i => ?_, ?_⟩
    · rw [hlin, he, hw]; split_ifs <;> ring
    · show (if r₀ = r₀ then (1 : ℤ) else 0) - 2 * w r₀ ≠ 0
      rw [if_pos rfl]; omega
