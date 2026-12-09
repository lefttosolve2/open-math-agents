import OMAStatements.S_mo_396672

open OMA.S_mo_396672
open scoped commutatorElement

namespace JohnsonAux

abbrev L (G : Type) [Group G] (k : ℕ) : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries k

theorem three_sub {G : Type} [Group G] (A B C N : Subgroup G) [N.Normal]
    (h1 : ⁅⁅B, C⁆, A⁆ ≤ N) (h2 : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  let f := QuotientGroup.mk' N
  have hf : ∀ K : Subgroup G, K ≤ N ↔ K.map f = ⊥ := by
    intro K
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have e1 : ⁅⁅B.map f, C.map f⁆, A.map f⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator]
    exact (hf _).mp h1
  have e2 : ⁅⁅C.map f, A.map f⁆, B.map f⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator]
    exact (hf _).mp h2
  have e3 := Subgroup.commutator_commutator_eq_bot_of_rotate e1 e2
  rw [← Subgroup.map_commutator, ← Subgroup.map_commutator] at e3
  exact (hf _).mpr e3

theorem graded (G : Type) [Group G] : ∀ i j : ℕ, ⁅L G i, L G j⁆ ≤ L G (i + j + 1) := by
  intro i
  induction i with
  | zero =>
    intro j
    have h : L G 0 = ⊤ := rfl
    rw [h, Subgroup.commutator_comm]
    exact le_of_eq (by simp [L, Subgroup.lowerCentralSeries_succ])
  | succ i ih =>
    intro j
    have hN : L G (i + 1 + j + 1) = L G (i + j + 2) := by
      congr 1; omega
    rw [hN]
    have hsucc : L G (i + 1) = ⁅L G i, ⊤⁆ := rfl
    rw [hsucc]
    apply three_sub (L G i) ⊤ (L G j) (L G (i + j + 2))
    · -- ⁅⁅⊤, L j⁆, L i⁆
      rw [Subgroup.commutator_comm (⊤ : Subgroup G) (L G j)]
      have h1 : ⁅L G j, ⊤⁆ = L G (j + 1) := rfl
      rw [h1, Subgroup.commutator_comm]
      have := ih (j + 1)
      have e : L G (i + (j + 1) + 1) = L G (i + j + 2) := by congr 1
      rw [e] at this
      exact this
    · -- ⁅⁅L j, L i⁆, ⊤⁆
      have h2 : ⁅L G j, L G i⁆ ≤ L G (i + j + 1) := by
        rw [Subgroup.commutator_comm]; exact ih j
      have h3 : ⁅⁅L G j, L G i⁆, (⊤ : Subgroup G)⁆ ≤ ⁅L G (i + j + 1), (⊤ : Subgroup G)⁆ :=
        Subgroup.commutator_mono h2 le_rfl
      exact h3

theorem shift (G : Type) [Group G] (α : G →* G) (j : ℕ) (hα : ∀ x, x⁻¹ * α x ∈ L G j) :
    ∀ i : ℕ, ∀ g ∈ L G i, g⁻¹ * α g ∈ L G (i + j) := by
  intro i
  induction i with
  | zero => intro g _; simpa using hα g
  | succ i ih =>
    have hnorm : (L G (i + 1 + j)).Normal := inferInstance
    let N := L G (i + 1 + j)
    let S : Subgroup G := MonoidHom.eqLocus ((QuotientGroup.mk' N).comp α) (QuotientGroup.mk' N)
    have hS : ∀ g, g ∈ S → g⁻¹ * α g ∈ N := by
      intro g hg
      have : QuotientGroup.mk' N (α g) = QuotientGroup.mk' N g := hg
      exact QuotientGroup.eq.mp this.symm
    have hS' : ∀ g, g⁻¹ * α g ∈ N → g ∈ S := by
      intro g hg
      show QuotientGroup.mk' N (α g) = QuotientGroup.mk' N g
      exact (QuotientGroup.eq.mpr hg).symm
    have hle : L G (i + 1) ≤ S := by
      have hsucc : L G (i + 1) = ⁅L G i, ⊤⁆ := rfl
      rw [hsucc, Subgroup.commutator_le]
      intro d hd y _
      have hu := ih d hd
      have hv := hα y
      set u := d⁻¹ * α d with hu_def
      set v := y⁻¹ * α y with hv_def
      have hαd : α d = d * u := by simp [hu_def]
      have hαy : α y = y * v := by simp [hv_def]
      have hNe : N = ⁅L G (i + j), ⊤⁆ := by
        show L G (i + 1 + j) = L G (i + j + 1)
        congr 1; omega
      have hUc : ∀ x : G, ⁅u, x⁆ ∈ N := by
        intro x
        rw [hNe]
        exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top x)
      have hDV : ⁅d, v⁆ ∈ N := by
        have := graded G i j
        have h2 : ⁅d, v⁆ ∈ L G (i + j + 1) := this (Subgroup.commutator_mem_commutator hd hv)
        have e : L G (i + j + 1) = N := by
          show _ = L G (i + 1 + j)
          congr 1; omega
        rw [e] at h2
        exact h2
      apply hS'
      -- work in the quotient
      let f := QuotientGroup.mk' N
      have hcomm : ∀ x : G, f u * f x = f x * f u := by
        intro x
        have := hUc x
        have h0 : f ⁅u, x⁆ = 1 := by
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact this
        rw [map_commutatorElement] at h0
        exact (commutatorElement_eq_one_iff_mul_comm.mp h0)
      have hdv : f d * f v = f v * f d := by
        have h0 : f ⁅d, v⁆ = 1 := by
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hDV
        rw [map_commutatorElement] at h0
        exact (commutatorElement_eq_one_iff_mul_comm.mp h0)
      have key : f (α ⁅d, y⁆) = f ⁅d, y⁆ := by
        rw [map_commutatorElement, hαd, hαy]
        simp only [commutatorElement_def, map_mul, map_inv]
        have hu' : ∀ x : G, (f u)⁻¹ * f x = f x * (f u)⁻¹ := by
          intro x
          have := (Commute.inv_left (show Commute (f u) (f x) from hcomm x))
          exact this.eq
        have hdv' : (f d)⁻¹ * f v = f v * (f d)⁻¹ :=
          (Commute.inv_left (show Commute (f d) (f v) from hdv)).eq
        calc f d * f u * (f y * f v) * (f d * f u)⁻¹ * (f y * f v)⁻¹
            = f d * f u * (f y * f v) * ((f u)⁻¹ * (f d)⁻¹) * ((f v)⁻¹ * (f y)⁻¹) := by
              simp [mul_inv_rev, mul_assoc]
          _ = f d * (f u * f y) * f v * ((f u)⁻¹ * (f d)⁻¹) * ((f v)⁻¹ * (f y)⁻¹) := by
              simp [mul_assoc]
          _ = f d * (f y * f u) * f v * ((f u)⁻¹ * (f d)⁻¹) * ((f v)⁻¹ * (f y)⁻¹) := by
              rw [hcomm y]
          _ = f d * f y * (f u * f v) * ((f u)⁻¹ * (f d)⁻¹) * ((f v)⁻¹ * (f y)⁻¹) := by
              simp [mul_assoc]
          _ = f d * f y * (f v * f u) * ((f u)⁻¹ * (f d)⁻¹) * ((f v)⁻¹ * (f y)⁻¹) := by
              rw [hcomm v]
          _ = f d * f y * f v * (f u * ((f u)⁻¹ * (f d)⁻¹)) * ((f v)⁻¹ * (f y)⁻¹) := by
              simp [mul_assoc]
          _ = f d * f y * f v * (f d)⁻¹ * ((f v)⁻¹ * (f y)⁻¹) := by
              simp [mul_assoc]
          _ = f d * f y * (f v * (f d)⁻¹) * ((f v)⁻¹ * (f y)⁻¹) := by
              simp [mul_assoc]
          _ = f d * f y * ((f d)⁻¹ * f v) * ((f v)⁻¹ * (f y)⁻¹) := by
              rw [hdv']
          _ = f d * f y * (f d)⁻¹ * (f y)⁻¹ := by
              simp [mul_assoc]
      exact QuotientGroup.eq.mp key.symm
    intro g hg
    have := hS g (hle hg)
    have e : L G (i + 1 + j) = N := rfl
    rw [e]; exact this

end JohnsonAux

open JohnsonAux

theorem comm_step (G : Type) [Group G] (α β : G →* G) (j : ℕ) (hα : ∀ x, x⁻¹ * α x ∈ L G j)
    (hβ : ∀ x, x⁻¹ * β x ∈ L G 1) (w : G) :
    (α (β w))⁻¹ * β (α w) ∈ L G (j + 1) := by
  obtain ⟨d, hd, hdw⟩ : ∃ d ∈ L G 1, β w = w * d := ⟨w⁻¹ * β w, hβ w, by simp⟩
  obtain ⟨c, hc, hcw⟩ : ∃ c ∈ L G j, α w = w * c := ⟨w⁻¹ * α w, hα w, by simp⟩
  have he := shift G α j hα 1 d hd
  have hf := shift G β 1 hβ j c hc
  obtain ⟨e, hee, hed⟩ : ∃ e ∈ L G (j + 1), α d = d * e :=
    ⟨d⁻¹ * α d, by rw [Nat.add_comm]; exact he, by simp⟩
  obtain ⟨f, hff, hfc⟩ : ∃ f ∈ L G (j + 1), β c = c * f :=
    ⟨c⁻¹ * β c, hf, by simp⟩
  have hX : ⁅d⁻¹, c⁻¹⁆ ∈ L G (j + 1) := by
    have h1 : ⁅L G 1, L G j⁆ ≤ ⁅(⊤ : Subgroup G), L G j⁆ := Subgroup.commutator_mono le_top le_rfl
    have h2 : ⁅(⊤ : Subgroup G), L G j⁆ = L G (j + 1) := by
      rw [Subgroup.commutator_comm]; rfl
    exact h2 ▸ h1 (Subgroup.commutator_mem_commutator ((L G 1).inv_mem hd) ((L G j).inv_mem hc))
  have e1 : α (β w) = w * c * (d * e) := by rw [hdw, map_mul, hcw, hed]
  have e2 : β (α w) = w * d * (c * f) := by rw [hcw, map_mul, hdw, hfc]
  rw [e1, e2]
  have : (w * c * (d * e))⁻¹ * (w * d * (c * f)) = e⁻¹ * ⁅d⁻¹, c⁻¹⁆ * f := by
    simp only [commutatorElement_def]; group
  rw [this]
  exact mul_mem (mul_mem ((L G (j + 1)).inv_mem hee) hX) hff

theorem J_comm {π M : Type} [Group π] [Group M] (ρ : M →* MulAut π) (j : ℕ) (a b : M)
    (ha : a ∈ J ρ j) (hb : b ∈ J ρ 1) : ⁅a, b⁆ ∈ J ρ (j + 1) := by
  have ha' : ∀ x, x⁻¹ * (ρ a).toMonoidHom x ∈ L π j := fun x => QuotientGroup.eq.mp (ha x).symm
  have hb' : ∀ x, x⁻¹ * (ρ b).toMonoidHom x ∈ L π 1 := fun x => QuotientGroup.eq.mp (hb x).symm
  intro x
  have hc := comm_step π (ρ a).toMonoidHom (ρ b).toMonoidHom j ha' hb'
    (ρ a⁻¹ (ρ b⁻¹ x))
  have hρ : ∀ (m : M) (y : π), ρ m (ρ m⁻¹ y) = y := by
    intro m y
    rw [← MulAut.mul_apply, ← map_mul]; simp
  have h1 : (ρ a).toMonoidHom ((ρ b).toMonoidHom (ρ a⁻¹ (ρ b⁻¹ x))) = ρ ⁅a, b⁆ x := by
    simp only [commutatorElement_def, map_mul, MulAut.mul_apply]
    rfl
  have h2 : (ρ b).toMonoidHom ((ρ a).toMonoidHom (ρ a⁻¹ (ρ b⁻¹ x))) = x := by
    show ρ b (ρ a (ρ a⁻¹ (ρ b⁻¹ x))) = x
    rw [hρ a, hρ b]
  rw [h1, h2] at hc
  exact (QuotientGroup.eq.mpr hc)

theorem OMA.solution : type_of% @OMA.S_mo_396672.main := by
  intro π M _ _ ρ n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono ih le_rfl).trans ?_
    rw [Subgroup.commutator_le]
    intro a ha b hb
    exact J_comm ρ (n + 1) a b ha hb
