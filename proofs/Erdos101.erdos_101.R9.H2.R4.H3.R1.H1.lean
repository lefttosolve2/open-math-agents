import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R1

/-! The moment-curve chart and incidence identity are from @joffewilliam (#71598).
A separating shear converts the normals to slope-intercept form for @bennybuoy (#79870). -/
namespace OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1

open Finset
open scoped Classical

noncomputable def quadRoots (v : Fin 3 → ℝ) : Finset ℝ :=
  if v 2 = 0 then
    if v 1 = 0 then ∅ else {-v 0 / v 1}
  else
    let s := Real.sqrt (v 1 ^ 2 - 4 * v 2 * v 0)
    {(-v 1 + s) / (2 * v 2), (-v 1 - s) / (2 * v 2)}

lemma mem_quadRoots_of_eval_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) {t : ℝ}
    (heval : v 0 + t * v 1 + t ^ 2 * v 2 = 0) :
    t ∈ quadRoots v := by
  unfold quadRoots
  by_cases h2 : v 2 = 0
  · rw [if_pos h2]
    by_cases h1 : v 1 = 0
    · exfalso
      have h0 : v 0 = 0 := by rw [h1, h2] at heval; linarith
      apply hv
      funext i
      fin_cases i <;> assumption
    · rw [if_neg h1, Finset.mem_singleton]
      rw [h2] at heval
      have : t * v 1 = -v 0 := by linarith
      field_simp [h1]
      linarith
  · rw [if_neg h2, Finset.mem_insert, Finset.mem_singleton]
    have hdisc : (2 * v 2 * t + v 1) ^ 2 = v 1 ^ 2 - 4 * v 2 * v 0 := by
      linear_combination 4 * v 2 * heval
    have hnn : 0 ≤ v 1 ^ 2 - 4 * v 2 * v 0 := by
      rw [← hdisc]
      exact sq_nonneg _
    set s := Real.sqrt (v 1 ^ 2 - 4 * v 2 * v 0)
    have hsq : (2 * v 2 * t + v 1) ^ 2 = s ^ 2 := by
      rw [hdisc, Real.sq_sqrt hnn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      field_simp [h2]
      linarith
    · right
      field_simp [h2]
      linarith

lemma exists_avoiding_moment_param (V : Finset (Fin 3 → ℝ)) (hVne0 : ∀ v ∈ V, v ≠ 0) :
    ∃ t : ℝ, ∀ v ∈ V, v 0 + t * v 1 + t ^ 2 * v 2 ≠ 0 := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (V.biUnion quadRoots)
  refine ⟨t, fun v hv h0 => ht (Finset.mem_biUnion.mpr ⟨v, hv, mem_quadRoots_of_eval_zero (hVne0 v hv) h0⟩)⟩

lemma chart_incidence_identity (t : ℝ) (w v : Fin 3 → ℝ)
    (hd : v 0 + t * v 1 + t ^ 2 * v 2 ≠ 0) :
    let d := v 0 + t * v 1 + t ^ 2 * v 2
    let φv : Fin 2 → ℝ := ![(v 1 + 2 * t * v 2) / d, v 2 / d]
    let ψw : Fin 3 → ℝ := ![-t * w 0 + w 1, t ^ 2 * w 0 - 2 * t * w 1 + w 2, w 0]
    ψw 0 * φv 0 + ψw 1 * φv 1 + ψw 2 = (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / d := by
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hd]
  ring

end OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1.H1 := by
  classical
  intro V W hVne0 hVindep h5 hW hWi
  obtain ⟨t, ht⟩ := OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1.exists_avoiding_moment_param V hVne0
  let d : (Fin 3 → ℝ) → ℝ := fun v => v 0 + t * v 1 + t ^ 2 * v 2
  let φ : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun v => ![(v 1 + 2 * t * v 2) / d v, v 2 / d v]
  let ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w => ![-t * w 0 + w 1, t ^ 2 * w 0 - 2 * t * w 1 + w 2, w 0]
  have hinc : ∀ w : Fin 3 → ℝ, ∀ v ∈ V,
      (ψ w) 0 * (φ v) 0 + (ψ w) 1 * (φ v) 1 + (ψ w) 2 = 0 ↔
        w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by
    intro w v hv
    have hdv : d v ≠ 0 := ht v hv
    have hid := OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1.chart_incidence_identity t w v hdv
    dsimp only at hid
    change (ψ w) 0 * (φ v) 0 + (ψ w) 1 * (φ v) 1 + (ψ w) 2 =
      (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / d v at hid
    rw [hid, div_eq_zero_iff]
    simp [hdv]
  have hφinj : Set.InjOn φ (V : Set (Fin 3 → ℝ)) := by
    intro u hu v hv heq
    have hu' : u ∈ V := hu
    have hv' : v ∈ V := hv
    have hdu : d u ≠ 0 := ht u hu'
    have hdv : d v ≠ 0 := ht v hv'
    by_contra hne
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h2eq : u 2 / d u = v 2 / d v := h1
    have h1eq : u 1 / d u = v 1 / d v := by
      have : u 1 / d u + 2 * t * (u 2 / d u) = v 1 / d v + 2 * t * (v 2 / d v) := by
        field_simp [hdu, hdv] at h0 ⊢
        linarith
      rw [h2eq] at this
      linarith
    have h0eq : u 0 / d u = v 0 / d v := by
      have hu_sum : u 0 / d u + t * (u 1 / d u) + t ^ 2 * (u 2 / d u) = 1 := by
        dsimp only [d] at hdu ⊢
        field_simp [hdu]
      have hv_sum : v 0 / d v + t * (v 1 / d v) + t ^ 2 * (v 2 / d v) = 1 := by
        dsimp only [d] at hdv ⊢
        field_simp [hdv]
      rw [h1eq, h2eq] at hu_sum
      linarith
    apply hVindep u hu' v hv' hne (d u / d v)
    funext i
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi3 with rfl | rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hdu, hdv] at h0eq ⊢
      linarith
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hdu, hdv] at h1eq ⊢
      linarith
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hdu, hdv] at h2eq ⊢
      linarith
  have cap (L : Fin 3 → ℝ) (hL : L 0 ≠ 0 ∨ L 1 ≠ 0) :
      ((V.image φ).filter (fun p => L 0*p 0+L 1*p 1+L 2=0)).card ≤ 4 := by
    let w : Fin 3 → ℝ := ![L 2, L 0 + t * L 2, L 1 + 2 * t * L 0 + t ^ 2 * L 2]
    have hψw : ψ w = L := by
      funext i
      fin_cases i <;> simp [ψ, w] <;> ring
    have hwne : w ≠ 0 := by
      intro hw0
      have hL0 : L = 0 := by
        rw [← hψw, hw0]
        funext i
        fin_cases i <;> simp [ψ]
      rcases hL with h | h <;> exact h (by rw [hL0]; rfl)
    have hfilt : (V.image φ).filter (fun p => L 0 * p 0 + L 1 * p 1 + L 2 = 0) =
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).image φ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hp⟩
        rw [← hψw] at hp
        exact ⟨v, ⟨hv, (hinc w v hv).mp hp⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hwv⟩, rfl⟩
        refine ⟨⟨v, hv, rfl⟩, ?_⟩
        rw [← hψw]
        exact (hinc w v hv).mpr hwv
    rw [hfilt, Finset.card_image_of_injOn (hφinj.mono (Finset.filter_subset _ V))]
    exact h5 w hwne
  have proper (w) (hw : w ∈ W) : ψ w 0 ≠ 0 ∨ ψ w 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h0, h1⟩ := hboth
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (hW w hw).2.ge)
    obtain ⟨hvV,hwv⟩ := Finset.mem_filter.mp hv
    have hdv : d v ≠ 0 := ht v hvV
    have hw0 : w 0 = 0 := by
      have hmul : w 0 * d v = 0 := by
        dsimp only [d]
        linear_combination hwv - v 1 * h0 - v 2 * h1 - 2 * t * v 2 * h0
      exact (mul_eq_zero.mp hmul).resolve_right hdv
    have hw1 : w 1 = 0 := by rw [hw0] at h0; linarith
    have hw2 : w 2 = 0 := by rw [hw0, hw1] at h1; linarith
    apply (hW w hw).1
    funext i
    fin_cases i <;> assumption
  let U := V.image φ
  let badP := (U ×ˢ U).image fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
    (z.2 0-z.1 0)/(z.1 1-z.2 1)
  let badW := W.image fun w => ψ w 1 / ψ w 0
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset (badP ∪ badW)
  let shear (u : Fin 2 → ℝ) : ℝ × ℝ := (u 0+k*u 1,u 1)
  have sep : Set.InjOn (fun u : Fin 2 → ℝ => (shear u).1) (U : Set _) := by
    intro u hu v hv he
    change u 0+k*u 1 = v 0+k*v 1 at he
    by_cases h : u 1 = v 1
    · funext i
      fin_cases i
      · rw [h] at he; exact add_right_cancel he
      · exact h
    · exact False.elim (hk (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,(div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩)))
  let den w := ψ w 1 - k*ψ w 0
  have dn w (hw : w ∈ W) : den w ≠ 0 := by
    intro he
    change ψ w 1 - k*ψ w 0 = 0 at he
    by_cases h : ψ w 0 = 0
    · exact (proper w hw).elim (fun H => H h) (fun H => H (by rw [h] at he; linarith))
    · exact hk (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,hw,(div_eq_iff h).mpr (by linarith)⟩))
  let label w : ℝ × ℝ := (-ψ w 0 / den w,-ψ w 2 / den w)
  have ij : Set.InjOn label (W : Set _) := by
    intro w hw z hz he
    have h0 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change -ψ w 0 / den w = -ψ z 0 / den z at h0
    change -ψ w 2 / den w = -ψ z 2 / den z at h2
    let s := den w / den z
    have A (i : Fin 3) (h : -ψ w i / den w = -ψ z i / den z) : ψ w i = s * ψ z i := by
      have eq := (div_eq_div_iff (dn w hw) (dn z hz)).mp h
      dsimp [s]
      field_simp [dn z hz]
      linarith
    have a0 := A 0 h0
    have a2 := A 2 h2
    have a1 : ψ w 1 = s * ψ z 1 := by
      have h : den w = s * den z := by dsimp [s]; field_simp [dn z hz]
      dsimp only [den] at h
      linear_combination h + k*a0
    by_contra hne
    apply hWi w hw z hz hne s
    have g0 : w 0 = s*z 0 := a2
    change -t*w 0+w 1 = s*(-t*z 0+z 1) at a0
    change t^2*w 0-2*t*w 1+w 2 = s*(t^2*z 0-2*t*z 1+z 2) at a1
    have g1 : w 1 = s*z 1 := by linear_combination a0 + t*g0
    have g2 : w 2 = s*z 2 := by linear_combination a1 - t^2*g0 + 2*t*g1
    funext i
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
  let P := U.image shear
  have proj : Set.InjOn Prod.fst (P : Set (ℝ × ℝ)) := by
    intro p hp q hq he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact congrArg shear (sep hu hv he)
  have si : Set.InjOn shear (U : Set _) := fun _ hu _ hv h => sep hu hv (congrArg Prod.fst h)
  refine ⟨P,W.image label,(Finset.card_image_of_injOn si).trans (Finset.card_image_of_injOn hφinj),
    Finset.card_image_of_injOn ij,proj,?_,?_⟩
  · intro m b
    let L : Fin 3 → ℝ := ![-m,1-m*k,-b]
    have hn : L 0 ≠ 0 ∨ L 1 ≠ 0 := by
      by_cases hm : m = 0
      · right; simp [L,hm]
      · left; simpa [L] using hm
    have eq : P.filter (fun p => p.2=m*p.1+b) =
        (U.filter fun u => L 0*u 0+L 1*u 1+L 2=0).image shear := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,?_⟩,rfl⟩
        change u 1=m*(u 0+k*u 1)+b at h
        change -m*u 0+(1-m*k)*u 1+-b=0
        linarith
      · intro hp
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hu,h⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem shear hu,?_⟩
        change -m*u 0+(1-m*k)*u 1+-b=0 at h
        change u 1=m*(u 0+k*u 1)+b
        linarith
    rw [eq]; exact Finset.card_image_le.trans (cap L hn)
  · intro l hl
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hl
    let g v := shear (φ v)
    have gi : Set.InjOn g (V : Set _) := si.comp hφinj (fun _ h => Finset.mem_image_of_mem _ h)
    have iffL v (hv : v ∈ V) :
        (g v).2=(label w).1*(g v).1+(label w).2 ↔ w 0*v 0+w 1*v 1+w 2*v 2=0 := by
      rw [← hinc w v hv]
      change φ v 1 = (-ψ w 0 / den w)*(φ v 0+k*φ v 1)+(-ψ w 2 / den w) ↔ _
      field_simp [dn w hw]
      dsimp [den]
      constructor <;> intro h <;> linarith
    have eq : P.filter (fun p => p.2=(label w).1*p.1+(label w).2) =
        (V.filter fun v => w 0*v 0+w 1*v 1+w 2*v 2=0).image g := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,(iffL v hv).mp hl⟩,rfl⟩
      · intro hp
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hv,hl⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv),(iffL v hv).mpr hl⟩
    rw [eq,Finset.card_image_of_injOn (gi.mono (Finset.coe_subset.mpr (Finset.filter_subset ..)))]
    exact (hW w hw).2
