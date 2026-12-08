import OMAStatements.S_mo_358467

namespace MO358467

abbrev M5 (R : Type*) := Matrix (Fin 5) (Fin 5) R

def E {R : Type*} [Zero R] [One R] (i j : Fin 5) : M5 R :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

def activePos : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 2), (0, 2), (3, 3), (4, 4)}

def gSub : Submodule ℝ (M5 ℝ) where
  carrier := {M | ∀ r c : Fin 5, (r, c) ∉ activePos → M r c = 0}
  add_mem' {x y} hx hy r c hrc := by simp [hx r c hrc, hy r c hrc]
  zero_mem' r c _ := rfl
  smul_mem' a {x} hx r c hrc := by simp [hx r c hrc]

def gMk (v : Fin 5 → ℝ) : M5 ℝ :=
  v 0 • E 0 1 + v 1 • E 1 2 + v 2 • E 0 2 + v 3 • E 3 3 + v 4 • E 4 4

lemma gMk_mem (v : Fin 5 → ℝ) : gMk v ∈ gSub := by
  intro r c hrc
  fin_cases r <;> fin_cases c <;>
    simp [gMk, E, activePos] at hrc ⊢

def gEquiv : (Fin 5 → ℝ) ≃ₗ[ℝ] gSub where
  toFun v := ⟨gMk v, gMk_mem v⟩
  map_add' u v := by
    apply Subtype.ext; ext r c
    fin_cases r <;> fin_cases c <;> simp [gMk, E]
  map_smul' a v := by
    apply Subtype.ext; ext r c
    fin_cases r <;> fin_cases c <;> simp [gMk, E]
  invFun x := ![x.1 0 1, x.1 1 2, x.1 0 2, x.1 3 3, x.1 4 4]
  left_inv v := by
    ext i; fin_cases i <;> simp [gMk, E]
  right_inv x := by
    apply Subtype.ext; ext r c
    by_cases hrc : (r, c) ∈ activePos
    · fin_cases r <;> fin_cases c <;> simp [activePos] at hrc <;> simp [gMk, E]
    · have h0 := x.2 r c hrc
      rw [h0]
      exact gMk_mem _ r c hrc

lemma finrank_gSub : Module.finrank ℝ gSub = 5 := by
  rw [← LinearEquiv.finrank_eq gEquiv, Module.finrank_fin_fun]

lemma gSub_comm_mem {x y : M5 ℝ} (hx : x ∈ gSub) (hy : y ∈ gSub) :
    x * y - y * x ∈ gSub := by
  have hx0 : ∀ r c : Fin 5, (r, c) ∉ activePos → x r c = 0 := hx
  have hy0 : ∀ r c : Fin 5, (r, c) ∉ activePos → y r c = 0 := hy
  intro r c hrc
  have hmul : ∀ (A B : M5 ℝ),
      (∀ i j : Fin 5, (i, j) ∉ activePos → A i j = 0) →
      (∀ i j : Fin 5, (i, j) ∉ activePos → B i j = 0) →
      (A * B) r c =
        if (r, c) = (0, 2) then A 0 1 * B 1 2
        else if (r, c) = (3, 3) then A 3 3 * B 3 3
        else if (r, c) = (4, 4) then A 4 4 * B 4 4
        else 0 := by
    intro A B hA hB
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five,
        hA 0 0 (by decide), hA 0 3 (by decide), hA 0 4 (by decide),
        hA 1 0 (by decide), hA 1 1 (by decide), hA 1 3 (by decide), hA 1 4 (by decide),
        hA 2 0 (by decide), hA 2 1 (by decide), hA 2 2 (by decide), hA 2 3 (by decide), hA 2 4 (by decide),
        hA 3 0 (by decide), hA 3 1 (by decide), hA 3 2 (by decide), hA 3 4 (by decide),
        hA 4 0 (by decide), hA 4 1 (by decide), hA 4 2 (by decide), hA 4 3 (by decide),
        hB 0 0 (by decide), hB 0 3 (by decide), hB 0 4 (by decide),
        hB 1 0 (by decide), hB 1 1 (by decide), hB 1 3 (by decide), hB 1 4 (by decide),
        hB 2 0 (by decide), hB 2 1 (by decide), hB 2 2 (by decide), hB 2 3 (by decide), hB 2 4 (by decide),
        hB 3 0 (by decide), hB 3 1 (by decide), hB 3 2 (by decide), hB 3 4 (by decide),
        hB 4 0 (by decide), hB 4 1 (by decide), hB 4 2 (by decide), hB 4 3 (by decide)]
  simp only [Matrix.sub_apply, hmul x y hx0 hy0, hmul y x hy0 hx0]
  fin_cases r <;> fin_cases c <;> simp [activePos] at hrc ⊢

def hSub : Submodule ℂ (M5 ℂ) where
  carrier := {M | M 3 3 = Complex.I * M 0 1 ∧ M 4 4 = Complex.I * M 1 2 ∧
    ∀ r c : Fin 5, (r, c) ∉ activePos → M r c = 0}
  add_mem' {x y} hx hy := by
    refine ⟨?_, ?_, fun r c hrc => by simp [hx.2.2 r c hrc, hy.2.2 r c hrc]⟩
    · simp [hx.1, hy.1, mul_add]
    · simp [hx.2.1, hy.2.1, mul_add]
  zero_mem' := ⟨by simp, by simp, fun _ _ _ => rfl⟩
  smul_mem' a {x} hx := by
    refine ⟨?_, ?_, fun r c hrc => by simp [hx.2.2 r c hrc]⟩
    · simp [hx.1]; ring
    · simp [hx.2.1]; ring

def Xmat : M5 ℂ := E 0 1 + Complex.I • E 3 3
def Ymat : M5 ℂ := E 1 2 + Complex.I • E 4 4
def Zmat : M5 ℂ := E 0 2

def hMk (v : Fin 3 → ℂ) : M5 ℂ :=
  v 0 • Xmat + v 1 • Ymat + v 2 • Zmat

lemma hMk_mem (v : Fin 3 → ℂ) : hMk v ∈ hSub := by
  refine ⟨?_, ?_, fun r c hrc => ?_⟩
  · simp [hMk, Xmat, Ymat, Zmat, E]; ring
  · simp [hMk, Xmat, Ymat, Zmat, E]; ring
  · fin_cases r <;> fin_cases c <;> simp [hMk, Xmat, Ymat, Zmat, E, activePos] at hrc ⊢

def hEquiv : (Fin 3 → ℂ) ≃ₗ[ℂ] hSub where
  toFun v := ⟨hMk v, hMk_mem v⟩
  map_add' u v := by
    apply Subtype.ext; ext r c
    fin_cases r <;> fin_cases c <;> simp [hMk, Xmat, Ymat, Zmat, E] <;> ring
  map_smul' a v := by
    apply Subtype.ext; ext r c
    fin_cases r <;> fin_cases c <;> simp [hMk, Xmat, Ymat, Zmat, E] <;> ring
  invFun x := ![x.1 0 1, x.1 1 2, x.1 0 2]
  left_inv v := by
    ext i; fin_cases i <;> simp [hMk, Xmat, Ymat, Zmat, E]
  right_inv x := by
    apply Subtype.ext; ext r c
    by_cases hrc : (r, c) ∈ activePos
    · fin_cases r <;> fin_cases c <;> simp [activePos] at hrc <;>
        simp [hMk, Xmat, Ymat, Zmat, E, x.2.1, x.2.2.1, mul_comm]
    · have h0 := x.2.2.2 r c hrc
      rw [h0]
      exact (hMk_mem _).2.2 r c hrc

lemma finrank_hSub : Module.finrank ℂ hSub = 3 := by
  rw [← LinearEquiv.finrank_eq hEquiv, Module.finrank_fin_fun]

lemma hSub_comm_eq {x y : M5 ℂ} (hx : x ∈ hSub) (hy : y ∈ hSub) :
    x * y - y * x = (x 0 1 * y 1 2 - y 0 1 * x 1 2) • Zmat := by
  have hx0 := hx.2.2
  have hy0 := hy.2.2
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, Zmat, E,
      hx0 0 0 (by decide), hx0 0 3 (by decide), hx0 0 4 (by decide),
      hx0 1 0 (by decide), hx0 1 1 (by decide), hx0 1 3 (by decide), hx0 1 4 (by decide),
      hx0 2 0 (by decide), hx0 2 1 (by decide), hx0 2 2 (by decide), hx0 2 3 (by decide), hx0 2 4 (by decide),
      hx0 3 0 (by decide), hx0 3 1 (by decide), hx0 3 2 (by decide), hx0 3 4 (by decide),
      hx0 4 0 (by decide), hx0 4 1 (by decide), hx0 4 2 (by decide), hx0 4 3 (by decide),
      hy0 0 0 (by decide), hy0 0 3 (by decide), hy0 0 4 (by decide),
      hy0 1 0 (by decide), hy0 1 1 (by decide), hy0 1 3 (by decide), hy0 1 4 (by decide),
      hy0 2 0 (by decide), hy0 2 1 (by decide), hy0 2 2 (by decide), hy0 2 3 (by decide), hy0 2 4 (by decide),
      hy0 3 0 (by decide), hy0 3 1 (by decide), hy0 3 2 (by decide), hy0 3 4 (by decide),
      hy0 4 0 (by decide), hy0 4 1 (by decide), hy0 4 2 (by decide), hy0 4 3 (by decide)] <;>
    ring

lemma Zmat_mem_hSub : Zmat ∈ hSub := by
  have := hMk_mem ![0, 0, 1]
  simpa [hMk] using this

lemma hSub_comm_mem {x y : M5 ℂ} (hx : x ∈ hSub) (hy : y ∈ hSub) :
    x * y - y * x ∈ hSub := by
  rw [hSub_comm_eq hx hy]
  exact hSub.smul_mem _ Zmat_mem_hSub

abbrev gComplex : Submodule ℂ (M5 ℂ) :=
  Submodule.span ℂ ((fun M : M5 ℝ => Matrix.map M (algebraMap ℝ ℂ)) '' (gSub : Set (M5 ℝ)))

lemma E_mem_gSub {i j : Fin 5} (hij : (i, j) ∈ activePos) : (E i j : M5 ℝ) ∈ gSub := by
  intro r c hrc
  simp only [E, Matrix.of_apply]
  split_ifs with h
  · exfalso; exact hrc (by rcases h with ⟨rfl, rfl⟩; exact hij)
  · rfl

lemma E_complex_mem_gComplex {i j : Fin 5} (hij : (i, j) ∈ activePos) :
    (E i j : M5 ℂ) ∈ gComplex := by
  refine Submodule.subset_span ⟨(E i j : M5 ℝ), E_mem_gSub hij, ?_⟩
  ext r c
  simp only [E, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma hSub_le_gComplex {x : M5 ℂ} (hx : x ∈ hSub) : x ∈ gComplex := by
  have heq : x = x 0 1 • (E 0 1 : M5 ℂ) + x 1 2 • (E 1 2 : M5 ℂ) + x 0 2 • (E 0 2 : M5 ℂ) +
      x 3 3 • (E 3 3 : M5 ℂ) + x 4 4 • (E 4 4 : M5 ℂ) := by
    ext r c
    by_cases hrc : (r, c) ∈ activePos
    · fin_cases r <;> fin_cases c <;> simp [activePos] at hrc <;> simp [E]
    · have h0 := hx.2.2 r c hrc
      rw [h0]
      fin_cases r <;> fin_cases c <;> simp [activePos] at hrc <;> simp [E]
  rw [heq]
  exact gComplex.add_mem (gComplex.add_mem (gComplex.add_mem (gComplex.add_mem
    (gComplex.smul_mem _ (E_complex_mem_gComplex (by decide)))
    (gComplex.smul_mem _ (E_complex_mem_gComplex (by decide))))
    (gComplex.smul_mem _ (E_complex_mem_gComplex (by decide))))
    (gComplex.smul_mem _ (E_complex_mem_gComplex (by decide))))
    (gComplex.smul_mem _ (E_complex_mem_gComplex (by decide)))

lemma gComplex_le_hSub_add_conj {y : M5 ℂ} (hy : y ∈ gComplex) :
    ∃ a ∈ hSub, ∃ b ∈ hSub, y = a + Matrix.map b (starRingEnd ℂ) := by
  let S : Submodule ℂ (M5 ℂ) :=
    { carrier := {w | ∃ a ∈ hSub, ∃ b ∈ hSub, w = a + Matrix.map b (starRingEnd ℂ)}
      add_mem' := by
        rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
        refine ⟨a1 + a2, hSub.add_mem ha1 ha2, b1 + b2, hSub.add_mem hb1 hb2, ?_⟩
        ext r c; simp [map_add]; ring
      zero_mem' := ⟨0, hSub.zero_mem, 0, hSub.zero_mem, by ext r c; simp⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨c • a, hSub.smul_mem c ha, (starRingEnd ℂ c) • b, hSub.smul_mem _ hb, ?_⟩
        ext r c'; simp [map_mul]; ring }
  have hle : gComplex ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨M, hM, rfl⟩
    let a : M5 ℂ := hMk ![(((M 0 1 : ℝ) : ℂ) - Complex.I * ((M 3 3 : ℝ) : ℂ)) / 2,
      (((M 1 2 : ℝ) : ℂ) - Complex.I * ((M 4 4 : ℝ) : ℂ)) / 2,
      ((M 0 2 : ℝ) : ℂ) / 2]
    refine ⟨a, hMk_mem _, a, hMk_mem _, ?_⟩
    ext r c
    by_cases hrc : (r, c) ∈ activePos
    · fin_cases r <;> fin_cases c <;> simp [activePos] at hrc <;>
        (apply Complex.ext <;> simp [a, hMk, Xmat, Ymat, Zmat, E, map_ofNat] <;> ring)
    · have hM0 : M r c = 0 := hM r c hrc
      have ha0 : a r c = 0 := (hMk_mem _).2.2 r c hrc
      simp [Matrix.map_apply, hM0, ha0]
  exact hle hy

lemma subalgebra_meets_conj (h' : Submodule ℂ (M5 ℂ)) (hle : h' ≤ hSub)
    (hcomm : ∀ x ∈ h', ∀ y ∈ h', x * y - y * x ∈ h') (hdim : Module.finrank ℂ h' = 2) :
    ∃ x ∈ h', x ≠ 0 ∧ Matrix.map x (starRingEnd ℂ) ∈ h' := by
  have hZ_ne : Zmat ≠ 0 := by
    intro h0
    have := congrArg (fun M : M5 ℂ => M 0 2) h0
    simp [Zmat, E] at this
  have hZ_conj : Matrix.map Zmat (starRingEnd ℂ) = Zmat := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Zmat, E]
  suffices hZ_in : Zmat ∈ h' from ⟨Zmat, hZ_in, hZ_ne, by rwa [hZ_conj]⟩
  let pi : h' →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun x => ![x.1 0 1, x.1 1 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  by_cases hker : LinearMap.ker pi = ⊥
  · have hinj : Function.Injective pi := LinearMap.ker_eq_bot.mp hker
    have hfin : Module.finrank ℂ h' = Module.finrank ℂ (Fin 2 → ℂ) := by
      rw [hdim, Module.finrank_fin_fun]
    have hsurj : Function.Surjective pi :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
    obtain ⟨u, hu⟩ := hsurj ![1, 0]
    obtain ⟨v, hv⟩ := hsurj ![0, 1]
    have hu01 : u.1 0 1 = 1 := by simpa [pi] using congrFun hu 0
    have hu12 : u.1 1 2 = 0 := by simpa [pi] using congrFun hu 1
    have hv01 : v.1 0 1 = 0 := by simpa [pi] using congrFun hv 0
    have hv12 : v.1 1 2 = 1 := by simpa [pi] using congrFun hv 1
    have hbr := hcomm u.1 u.2 v.1 v.2
    rw [hSub_comm_eq (hle u.2) (hle v.2), hu01, hu12, hv01, hv12] at hbr
    simpa using hbr
  · obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hx01 : x.1 0 1 = 0 := by simpa [pi] using congrFun hxker 0
    have hx12 : x.1 1 2 = 0 := by simpa [pi] using congrFun hxker 1
    set c0 : ℂ := x.1 0 2
    have hx_eq : x.1 = c0 • Zmat := by
      have hxh := hle x.2
      ext r c
      by_cases hrc : (r, c) ∈ activePos
      · fin_cases r <;> fin_cases c <;> simp [activePos] at hrc <;>
          simp [Zmat, E, hx01, hx12, hxh.1, hxh.2.1, c0]
      · have h0 := hxh.2.2 r c hrc
        have hz0 : Zmat r c = 0 := Zmat_mem_hSub.2.2 r c hrc
        simp [h0, hz0]
    have hc_ne : c0 ≠ 0 := by
      intro hc0
      apply hxne
      apply Subtype.ext
      rw [hx_eq, hc0, zero_smul]; rfl
    have hZ_eq : Zmat = c0⁻¹ • x.1 := by
      rw [hx_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    rw [hZ_eq]
    exact h'.smul_mem _ x.2

lemma main_proof :
    ∃ (m n : ℕ) (g : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ))
      (h : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ)),
      (∀ x ∈ g, ∀ y ∈ g, x * y - y * x ∈ g) ∧ (∀ x ∈ h, ∀ y ∈ h, x * y - y * x ∈ h) ∧
      Module.finrank ℝ g = 2 * n + 1 ∧ Module.finrank ℂ h = n + 1 ∧
      (∀ x ∈ h, x ∈ Submodule.span ℂ ((fun M : Matrix (Fin m) (Fin m) ℝ => Matrix.map M (algebraMap ℝ ℂ)) ''
        (g : Set (Matrix (Fin m) (Fin m) ℝ)))) ∧
      (∀ y ∈ Submodule.span ℂ ((fun M : Matrix (Fin m) (Fin m) ℝ => Matrix.map M (algebraMap ℝ ℂ)) ''
        (g : Set (Matrix (Fin m) (Fin m) ℝ))),
        ∃ a ∈ h, ∃ b ∈ h, y = a + Matrix.map b (starRingEnd ℂ)) ∧
      ∀ h' : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ), h' ≤ h →
        (∀ x ∈ h', ∀ y ∈ h', x * y - y * x ∈ h') → Module.finrank ℂ h' = n →
        ∃ x ∈ h', x ≠ 0 ∧ Matrix.map x (starRingEnd ℂ) ∈ h' :=
  ⟨5, 2, gSub, hSub, fun _ hx _ hy => gSub_comm_mem hx hy, fun _ hx _ hy => hSub_comm_mem hx hy,
    finrank_gSub, finrank_hSub, fun _ hx => hSub_le_gComplex hx,
    fun _ hy => gComplex_le_hSub_add_conj hy, subalgebra_meets_conj⟩

end MO358467

theorem OMA.solution : type_of% @OMA.S_mo_358467.main :=
  MO358467.main_proof
