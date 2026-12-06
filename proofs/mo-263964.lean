import OMAStatements.S_mo_263964

namespace OMA.Disp
open OMA.S_mo_263964 Polynomial

noncomputable def Sh : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ (fun n : ℕ => n + 1)

lemma Sh_apply (f : ℕ → ℂ) (n : ℕ) : Sh f n = f (n+1) := rfl

lemma hmul_add_left (g1 g2 h : ℕ → ℂ) : hmul (g1+g2) h = hmul g1 h + hmul g2 h := by
  funext n; simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hmul_add_right (g h1 h2 : ℕ → ℂ) : hmul g (h1+h2) = hmul g h1 + hmul g h2 := by
  funext n; simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hmul_smul_left (c : ℂ) (g h : ℕ → ℂ) : hmul (c • g) h = c • hmul g h := by
  funext n; simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hmul_smul_right (c : ℂ) (g h : ℕ → ℂ) : hmul g (c • h) = c • hmul g h := by
  funext n; simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hmul_zero_left (h : ℕ → ℂ) : hmul 0 h = 0 := by
  funext n; simp [hmul]

lemma hmul_zero_right (h : ℕ → ℂ) : hmul h 0 = 0 := by
  funext n; simp [hmul]

lemma hmul_sub_left (g1 g2 h : ℕ → ℂ) : hmul (g1-g2) h = hmul g1 h - hmul g2 h := by
  funext n; simp only [hmul, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hmul_sub_right (g h1 h2 : ℕ → ℂ) : hmul g (h1-h2) = hmul g h1 - hmul g h2 := by
  funext n; simp only [hmul, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hmul_zero_apply (g h : ℕ → ℂ) : hmul g h 0 = g 0 * h 0 := by
  simp [hmul]

lemma Sh_hmul (g h : ℕ → ℂ) : Sh (hmul g h) = hmul (Sh g) h + hmul g (Sh h) := by
  funext n
  simp only [Sh_apply, hmul, Pi.add_apply]
  have := Finset.sum_choose_succ_mul (R := ℂ) (fun i j => g i * h j) n
  simp only [← mul_assoc] at this
  rw [this, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have : n - i + 1 = n + 1 - i := by simp at hi; omega
  rw [this]

lemma T_hmul (a b : ℂ) (g h : ℕ → ℂ) :
    (Sh - (a+b) • 1) (hmul g h) = hmul ((Sh - a • 1) g) h + hmul g ((Sh - b • 1) h) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Sh_hmul,
    hmul_sub_left, hmul_sub_right, hmul_smul_left, hmul_smul_right, add_smul, LinearMap.add_apply]
  abel

lemma pow_hmul (a b : ℂ) : ∀ N k l : ℕ, k + l ≤ N → ∀ g h : ℕ → ℂ,
    ((Sh - a • 1)^k) g = 0 → ((Sh - b • 1)^l) h = 0 → ((Sh - (a+b) • 1)^N) (hmul g h) = 0 := by
  intro N
  induction N with
  | zero =>
    intro k l hkl g h hg hh
    have : k = 0 := by omega
    subst this
    simp at hg; subst hg; simp [hmul_zero_left]
  | succ N ih =>
    intro k l hkl g h hg hh
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp at hg; subst hg; simp [hmul_zero_left]
    rcases Nat.eq_zero_or_pos l with hl | hl
    · subst hl; simp at hh; subst hh; simp [hmul_zero_right]
    rw [pow_succ, Module.End.mul_apply, T_hmul, map_add]
    have h1 := ih (k-1) l (by omega) ((Sh - a • 1) g) h (by
      rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hk]; exact hg) hh
    have h2 := ih k (l-1) (by omega) g ((Sh - b • 1) h) hg (by
      rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hl]; exact hh)
    rw [h1, h2, add_zero]

noncomputable abbrev V (a : ℂ) : Submodule ℂ (ℕ → ℂ) := Sh.maxGenEigenspace a

lemma hmul_mem_V {a b : ℂ} {g h : ℕ → ℂ} (hg : g ∈ V a) (hh : h ∈ V b) : hmul g h ∈ V (a+b) := by
  rw [Module.End.mem_maxGenEigenspace] at *
  obtain ⟨k, hk⟩ := hg
  obtain ⟨l, hl⟩ := hh
  exact ⟨k+l, pow_hmul a b (k+l) k l le_rfl g h hk hl⟩


noncomputable abbrev W : Submodule ℂ (ℕ → ℂ) := ⨆ a, V a

lemma V_le_W (a : ℂ) : V a ≤ W := le_iSup V a

lemma Sh_pow_apply (k : ℕ) (f : ℕ → ℂ) (n : ℕ) : (Sh ^ k) f n = f (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, Sh_apply, ih]; congr 1; omega

lemma ker_le_W : ∀ (n : ℕ) (P : ℂ[X]), P.natDegree ≤ n → P ≠ 0 →
    LinearMap.ker (aeval Sh P) ≤ W := by
  intro n
  induction n with
  | zero =>
    intro P hd hP x hx
    rw [Polynomial.eq_C_of_natDegree_le_zero hd] at hP hx
    have hc : P.coeff 0 ≠ 0 := by intro h; apply hP; rw [h, map_zero]
    rw [LinearMap.mem_ker, aeval_C, Module.algebraMap_end_apply, smul_eq_zero] at hx
    rcases hx with h | h
    · exact absurd h hc
    · rw [h]; exact zero_mem _
  | succ n ih =>
    intro P hd hP
    by_cases hdn : P.natDegree ≤ n
    · exact ih P hdn hP
    have hdeg : P.degree ≠ 0 := by
      intro h
      have := (Polynomial.natDegree_eq_zero_iff_degree_le_zero (p := P)).2 h.le
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdeg
    obtain ⟨q, hPq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
    have hm : 0 < P.rootMultiplicity a := (Polynomial.rootMultiplicity_pos hP).2 ha
    have hq : q ≠ 0 := by rintro rfl; simp at hPq; exact hP hPq
    have hdq : q.natDegree ≤ n := by
      have := congrArg Polynomial.natDegree hPq
      rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)) hq,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at this
      omega
    have hcop : IsCoprime ((X - C a) ^ P.rootMultiplicity a) q :=
      ((Polynomial.irreducible_X_sub_C a).coprime_pow_of_not_dvd _ hndvd).symm
    rw [hPq, ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ hcop]
    refine sup_le ?_ (ih q hdq hq)
    intro x hx
    apply V_le_W a
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨P.rootMultiplicity a, ?_⟩
    rw [LinearMap.mem_ker, map_pow, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one] at hx
    exact hx

lemma linRec_mem_W {f : ℕ → ℂ} (hf : LinRec f) : f ∈ W := by
  obtain ⟨r, c, hrec⟩ := hf
  let P : ℂ[X] := X ^ r - ∑ i : Fin r, C (c i) * X ^ (i : ℕ)
  have hP : P ≠ 0 := by
    intro h
    have := congrArg (fun p => Polynomial.coeff p r) h
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_zero] at this
    · simp at this
    · intro i _
      have : r ≠ (i : ℕ) := by have := i.isLt; omega
      simp [this]
  apply ker_le_W P.natDegree P le_rfl hP
  rw [LinearMap.mem_ker]
  funext n
  simp only [P, map_sub, map_sum, map_mul, aeval_X_pow, aeval_C, LinearMap.sub_apply,
    LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Sh_pow_apply, Pi.zero_apply]
  rw [hrec n, sub_self]

lemma hmul_mem_W {g h : ℕ → ℂ} (hg : g ∈ W) (hh : h ∈ W) : hmul g h ∈ W := by
  refine Submodule.iSup_induction V (motive := fun g => hmul g h ∈ W) hg ?_ ?_ ?_
  · intro a g hga
    refine Submodule.iSup_induction V (motive := fun h => hmul g h ∈ W) hh ?_ ?_ ?_
    · intro b h hhb; exact V_le_W _ (hmul_mem_V hga hhb)
    · rw [hmul_zero_right]; exact zero_mem _
    · intro x y hx hy; rw [hmul_add_right]; exact add_mem hx hy
  · rw [hmul_zero_left]; exact zero_mem _
  · intro x y hx hy; rw [hmul_add_left]; exact add_mem hx hy


open scoped Classical in
noncomputable def Lsum : (Π₀ a : ℂ, V a) →ₗ[ℂ] (ℕ → ℂ) := DFinsupp.lsum ℕ (fun a => (V a).subtype)

lemma Lsum_inj : Function.Injective Lsum :=
  (Module.End.independent_maxGenEigenspace Sh).dfinsupp_lsum_injective

lemma range_Lsum : LinearMap.range Lsum = W := (Submodule.iSup_eq_range_dfinsupp_lsum V).symm

open scoped Classical in
noncomputable def D0 : (Π₀ a : ℂ, V a) →ₗ[ℂ] ℂ :=
  DFinsupp.lsum ℕ (fun a => a • ((LinearMap.proj 0 : (ℕ → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (V a).subtype))

open scoped Classical in
noncomputable def Dt (x : ℕ → ℂ) : ℂ :=
  if hx : x ∈ LinearMap.range Lsum then D0 (Classical.choose hx) else 0

lemma Dt_Lsum (F : Π₀ a : ℂ, V a) : Dt (Lsum F) = D0 F := by
  have hx : Lsum F ∈ LinearMap.range Lsum := ⟨F, rfl⟩
  rw [Dt, dif_pos hx]
  congr 1
  exact Lsum_inj (Classical.choose_spec hx)

lemma Dt_add {x y : ℕ → ℂ} (hx : x ∈ W) (hy : y ∈ W) : Dt (x + y) = Dt x + Dt y := by
  rw [← range_Lsum] at hx hy
  obtain ⟨F, rfl⟩ := hx
  obtain ⟨G, rfl⟩ := hy
  rw [← map_add, Dt_Lsum, Dt_Lsum, Dt_Lsum, map_add]

lemma Dt_smul (c : ℂ) {x : ℕ → ℂ} (hx : x ∈ W) : Dt (c • x) = c * Dt x := by
  rw [← range_Lsum] at hx
  obtain ⟨F, rfl⟩ := hx
  rw [← map_smul, Dt_Lsum, Dt_Lsum, map_smul, smul_eq_mul]

lemma Dt_zero : Dt 0 = 0 := by
  have := Dt_Lsum 0
  rw [map_zero, map_zero] at this
  exact this

lemma Dt_V {a : ℂ} {v : ℕ → ℂ} (hv : v ∈ V a) : Dt v = a * v 0 := by
  classical
  have : v = Lsum (DFinsupp.single a ⟨v, hv⟩) := by
    simp [Lsum, DFinsupp.lsum_single]
  rw [this, Dt_Lsum]
  simp [D0, Lsum, DFinsupp.lsum_single]

lemma Dt_hmul' (g : ℕ → ℂ) (hg : g ∈ W) :
    ∀ h, h ∈ W → Dt (hmul g h) = g 0 * Dt h + h 0 * Dt g := by
  refine Submodule.iSup_induction' V
    (motive := fun g _ => ∀ h, h ∈ W → Dt (hmul g h) = g 0 * Dt h + h 0 * Dt g) ?_ ?_ ?_ hg
  · intro a g hga h hh
    refine Submodule.iSup_induction' V
      (motive := fun h _ => Dt (hmul g h) = g 0 * Dt h + h 0 * Dt g) ?_ ?_ ?_ hh
    · intro b h hhb
      rw [Dt_V (hmul_mem_V hga hhb), Dt_V hga, Dt_V hhb, hmul_zero_apply]; ring
    · simp [hmul_zero_right, Dt_zero]
    · intro x y hx hy ex ey
      rw [hmul_add_right, Dt_add (hmul_mem_W (V_le_W a hga) hx) (hmul_mem_W (V_le_W a hga) hy),
        ex, ey, Dt_add hx hy, Pi.add_apply]; ring
  · intro h _; simp [hmul_zero_left, Dt_zero]
  · intro x y hx hy ex ey h hh
    rw [hmul_add_left, Dt_add (hmul_mem_W hx hh) (hmul_mem_W hy hh), ex h hh, ey h hh,
      Dt_add hx hy, Pi.add_apply]; ring

lemma Dt_hmul {g h : ℕ → ℂ} (hg : g ∈ W) (hh : h ∈ W) :
    Dt (hmul g h) = g 0 * Dt h + h 0 * Dt g := Dt_hmul' g hg h hh

def K1 : Submodule ℂ (ℕ → ℂ) where
  carrier := {x | x ∈ W ∧ x 0 = 0}
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨zero_mem _, rfl⟩
  smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, by simp [hx.2]⟩

def K2 : Submodule ℂ (ℕ → ℂ) where
  carrier := {x | x ∈ W ∧ Dt x = 0}
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [Dt_add ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, Dt_zero⟩
  smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, by
    show Dt (c • x) = 0; rw [Dt_smul c hx.1, hx.2, mul_zero]⟩

lemma npow0_le : npow ℂ 0 ≤ W := Submodule.span_le.2 (fun f hf => linRec_mem_W hf)

lemma npow1_le : npow ℂ 1 ≤ K1 := by
  show Submodule.span ℂ _ ≤ K1
  rw [Submodule.span_le]
  rintro x ⟨g, h, hg, hg0, hh, rfl⟩
  exact ⟨hmul_mem_W (linRec_mem_W hg) (npow0_le hh), by rw [hmul_zero_apply, hg0, zero_mul]⟩

lemma npow2_le : npow ℂ 2 ≤ K2 := by
  show Submodule.span ℂ _ ≤ K2
  rw [Submodule.span_le]
  rintro x ⟨g, h, hg, hg0, hh, rfl⟩
  have hh' := npow1_le hh
  refine ⟨hmul_mem_W (linRec_mem_W hg) hh'.1, ?_⟩
  show Dt _ = 0
  rw [Dt_hmul (linRec_mem_W hg) hh'.1, hg0, hh'.2]; ring


lemma mpow_of_vanish : ∀ (i : ℕ) (f : ℕ → ℂ), (∀ n < i, f n = 0) → f ∈ mpow ℂ i := by
  intro i
  induction i with
  | zero => intro f _; show f ∈ (⊤ : Submodule ℂ (ℕ → ℂ)); exact Submodule.mem_top
  | succ i ih =>
    intro f hf
    let d1 : ℕ → ℂ := fun n => if n = 1 then 1 else 0
    let g : ℕ → ℂ := fun n => f (n+1) / ((n:ℂ)+1)
    have hg : g ∈ mpow ℂ i := ih g (fun n hn => by simp [g, hf (n+1) (by omega)])
    show f ∈ Submodule.span ℂ _
    apply Submodule.subset_span
    refine ⟨d1, g, by simp [d1], hg, ?_⟩
    funext n
    cases n with
    | zero => rw [hmul_zero_apply, hf 0 (by omega)]; simp [d1]
    | succ m =>
      simp only [hmul]
      rw [Finset.sum_eq_single 1]
      · simp only [d1, g, if_pos rfl, Nat.choose_one_right, mul_one]
        have : m + 1 - 1 = m := by omega
        rw [this]
        have hne : ((m:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        push_cast
        field_simp
      · intro j _ hj; simp [d1, hj]
      · intro h; simp at h

end OMA.Disp

open OMA.Disp in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263964.main) := by
  intro hmain
  obtain ⟨_, h2⟩ := hmain ℂ
  obtain ⟨i, hi⟩ := h2 2
  let f : ℕ → ℂ := fun n => if n < i then 0 else 1
  have hrec : OMA.S_mo_263964.LinRec f := by
    refine ⟨i+1, fun j => if (j:ℕ) = i then 1 else 0, ?_⟩
    intro n
    rw [Finset.sum_eq_single ⟨i, by omega⟩]
    · simp [f]; omega
    · intro j _ hj
      have : (j:ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm : f ∈ OMA.S_mo_263964.mpow ℂ i := mpow_of_vanish i f (fun n hn => by simp [f, hn])
  have hK := npow2_le (hi f hrec hm)
  have e1 : (fun _ : ℕ => (1:ℂ)) ∈ V 1 := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    funext n; simp [Sh_apply]
  have e2 : (f - fun _ => (1:ℂ)) ∈ V 0 := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨i, ?_⟩
    funext n
    simp only [zero_smul, sub_zero]
    rw [Sh_pow_apply]
    simp [f]
  have hsplit : f = (fun _ => (1:ℂ)) + (f - fun _ => (1:ℂ)) := by abel
  have hD : Dt f = 1 := by
    rw [hsplit, Dt_add (V_le_W _ e1) (V_le_W _ e2), Dt_V e1, Dt_V e2]; simp
  have h0 : Dt f = 0 := hK.2
  rw [hD] at h0
  exact one_ne_zero h0
