import OMAStatements.S_mo_458470

open Matrix Finset Equiv

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn hnz
  let I : Matrix (Fin n) (Fin n) k := 1
  let J : Matrix (Fin n) (Fin n) k := Matrix.of (fun _ _ => 1)
  let W : (Fin n → k) := fun _ => 1
  let D (b c : k) := b • I + c • J
  have hform (b c : k) (v : (Fin n → k)) :
      (D b c).mulVec v = fun i => b*v i+c*(∑ j, v j) := by
    have hJ : J.mulVec v = fun _ => ∑ j, v j := by
      funext i
      simp [J, Matrix.mulVec, dotProduct]
    change (b • (1 : Matrix (Fin n) (Fin n) k) + c • J).mulVec v = _
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hJ]
    rfl
  have hsum (σ : Perm (Fin n)) (v : (Fin n → k)) : (∑ i, (v ∘ σ) i) = ∑ i, v i :=
    Equiv.sum_comp σ v
  have hcomm (b c : k) (σ : Perm (Fin n)) (v : (Fin n → k)) :
      (D b c).mulVec (v ∘ σ) = ((D b c).mulVec v) ∘ σ := by
    rw [hform, hform, hsum]
    rfl
  have hconst (b c : k) : (D b c).mulVec W = (b+c*(n:k)) • W := by
    rw [hform]
    funext i
    simp [W, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
  have hzero (b c : k) (v : (Fin n → k)) (hv : ∑ i, v i = 0) :
      (D b c).mulVec v = b • v := by
    rw [hform, hv]
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  constructor
  · intro M
    constructor
    · intro hm
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := by intro he; have := congrArg Fin.val he; contradiction
      have hentries (σ : Perm (Fin n)) (i j : Fin n) : M i j = M (σ i) (σ j) := by
        let v : (Fin n → k) := Pi.single (σ j) (1 : k)
        have he : v ∘ σ = Pi.single j (1 : k) := by
          funext l
          simp [v, Pi.single_apply, σ.injective.eq_iff]
        have hh := hm σ v
        rw [he] at hh
        change M.mulVec (Pi.single j (1:k)) = (M.mulVec (Pi.single (σ j) (1:k))) ∘ σ at hh
        rw [mulVec_single_one, mulVec_single_one] at hh
        exact congrFun hh i
      have hdiag (i : Fin n) : M i i = M i₀ i₀ := by
        simpa using hentries (swap i i₀) i i
      have hoff (i j : Fin n) (hij : i ≠ j) : M i j = M i₀ i₁ := by
        let s := swap i i₀
        have hs : s i = i₀ := swap_apply_left _ _
        have hsj : i₀ ≠ s j := by rw [← hs]; exact s.injective.ne hij
        let t := swap (s j) i₁
        have h₀ : t (s i) = i₀ := by rw [hs]; exact swap_apply_of_ne_of_ne hsj h01
        have h₁ : t (s j) = i₁ := swap_apply_left _ _
        simpa only [Equiv.trans_apply, h₀, h₁] using hentries (s.trans t) i j
      let c := M i₀ i₁
      let b := M i₀ i₀-c
      have hM : M = D b c := by
        ext i j
        by_cases hij : i=j
        · subst j
          rw [hdiag]
          simp [D,J,I, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, b]
        · rw [hoff i j hij]
          simp [D,J,I,Matrix.one_apply_ne hij,Matrix.smul_apply, smul_eq_mul,c]
      exact ⟨b+c*(n:k), b, hM ▸ hconst b c, hM ▸ hzero b c⟩
    · rintro ⟨a,b,ha,hb⟩
      let c := (a-b)/(n:k)
      have hact (v : (Fin n → k)) : M.mulVec v = (D b c).mulVec v := by
        let t := (∑ i, v i)/(n:k)
        let w := v - t • W
        have hsumw : ∑ i, w i = 0 := by
          simp [w, W, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, nsmul_eq_mul, t, div_mul_cancel₀, hnz,
            mul_comm (n:k)]
        have hv : v = w + t • W := by simp [w]
        conv_lhs => rw [hv, mulVec_add, mulVec_smul, hb w hsumw, ha]
        rw [hform]
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, W, Pi.sub_apply, mul_one]
        dsimp only [c,t]
        field_simp [hnz] <;> ring
      intro σ v
      rw [hact, hact]
      exact hcomm b c σ v
  · intro a b
    let c := (a-b)/(n:k)
    refine ⟨D b c, hcomm b c, ?_, hzero b c⟩
    rw [hconst]
    congr 1
    dsimp only [c]
    rw [div_mul_cancel₀ _ hnz]
    ring
