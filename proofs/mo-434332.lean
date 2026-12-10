import OMAStatements.S_mo_434332
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_434332

private local instance instLieRingRing (R : Type*) [Ring R] : LieRing R :=
  LieRing.ofAssociativeRing

section BasicRelations

private lemma glE_lie_eq {n : ℕ} {k : Type*} [CommRing k] (i j a b : Fin n) :
    glE n k i j * glE n k a b - glE n k a b * glE n k i j =
      (if j = a then glE n k i b else 0) - (if b = i then glE n k a j else 0) := by
  have h1 : glE n k i j * glE n k a b - glE n k a b * glE n k i j =
      UniversalEnvelopingAlgebra.ι k
        (Matrix.single i j (1 : k) * Matrix.single a b (1 : k) -
         Matrix.single a b (1 : k) * Matrix.single i j (1 : k)) := by
    have hmap := (UniversalEnvelopingAlgebra.ι k (L := Matrix (Fin n) (Fin n) k)).map_lie
      (Matrix.single i j (1 : k)) (Matrix.single a b (1 : k))
    exact hmap.symm
  rw [h1]
  have hmul1 : Matrix.single i j (1 : k) * Matrix.single a b (1 : k) =
      if j = a then Matrix.single i b (1 : k) else 0 := by
    by_cases h : j = a
    · subst h; simp [Matrix.single_mul_single_same]
    · simp [h, Matrix.single_mul_single_of_ne]
  have hmul2 : Matrix.single a b (1 : k) * Matrix.single i j (1 : k) =
      if b = i then Matrix.single a j (1 : k) else 0 := by
    by_cases h : b = i
    · subst h; simp [Matrix.single_mul_single_same]
    · simp [h, Matrix.single_mul_single_of_ne]
  rw [hmul1, hmul2, map_sub]
  congr 1
  · split_ifs <;> simp [glE]
  · split_ifs <;> simp [glE]

private lemma glE_diag_comm {n : ℕ} {k : Type*} [CommRing k] (i j : Fin n) :
    Commute (glE n k i i) (glE n k j j) := by
  rw [Commute, SemiconjBy]
  have h := glE_lie_eq (n := n) (k := k) i i j j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, sub_self] at h
    exact sub_eq_zero.mp h

private lemma matrix_eq_sum_single {n : ℕ} {k : Type*} [CommRing k]
    (M : Matrix (Fin n) (Fin n) k) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : k) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma mem_center_of_comm_glE {n : ℕ} {k : Type*} [CommRing k]
    (z : Ugl n k) (hz : ∀ i j : Fin n, z * glE n k i j = glE n k i j * z) :
    z ∈ Subalgebra.center k (Ugl n k) := by
  let S : Subalgebra k (Ugl n k) := Subalgebra.centralizer k {z}
  have hι_mem : ∀ M : Matrix (Fin n) (Fin n) k,
      UniversalEnvelopingAlgebra.ι k M ∈ S := by
    intro M
    rw [matrix_eq_sum_single M]
    simp only [map_sum, map_smul]
    refine S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem ?_ (M i j)
    rw [Subalgebra.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact hz i j
  let f : Matrix (Fin n) (Fin n) k →ₗ⁅k⁆ S :=
    { toFun := fun M => ⟨UniversalEnvelopingAlgebra.ι k M, hι_mem M⟩
      map_add' := fun M N => Subtype.ext (map_add _ M N)
      map_smul' := fun c M => Subtype.ext (map_smul _ c M)
      map_lie' := fun {M N} => Subtype.ext ((UniversalEnvelopingAlgebra.ι k).map_lie M N) }
  let g : Ugl n k →ₐ[k] S := UniversalEnvelopingAlgebra.lift k f
  have hcomp : S.val.comp g = AlgHom.id k (Ugl n k) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro M
    change (g (UniversalEnvelopingAlgebra.ι k M)).1 = UniversalEnvelopingAlgebra.ι k M
    simp [g, f]
  rw [Subalgebra.mem_center_iff]
  intro u
  have hu : u ∈ S := by
    have hgu : (g u).1 = u := AlgHom.congr_fun hcomp u
    rw [← hgu]
    exact (g u).2
  rw [Subalgebra.mem_centralizer_iff] at hu
  exact (hu z (Set.mem_singleton z)).symm

private lemma comm_of_lie {R : Type*} [Ring R] {z x y : R}
    (hx : z * x = x * z) (hy : z * y = y * z) :
    z * (x * y - y * x) = (x * y - y * x) * z := by
  calc z * (x * y - y * x)
      = (z * x) * y - (z * y) * x := by noncomm_ring
    _ = (x * z) * y - (y * z) * x := by rw [hx, hy]
    _ = x * (z * y) - y * (z * x) := by noncomm_ring
    _ = x * (y * z) - y * (x * z) := by rw [hx, hy]
    _ = (x * y - y * x) * z := by noncomm_ring

private lemma comm_glE_of_adj {n : ℕ} {k : Type*} [CommRing k] (z : Ugl n k)
    (hdiag : ∀ i : Fin n, z * glE n k i i = glE n k i i * z)
    (hup : ∀ (i j : Fin n), i.1 + 1 = j.1 → z * glE n k i j = glE n k i j * z)
    (hdn : ∀ (i j : Fin n), j.1 + 1 = i.1 → z * glE n k i j = glE n k i j * z) :
    ∀ a b : Fin n, z * glE n k a b = glE n k a b * z := by
  have hlt : ∀ d : ℕ, ∀ (a b : Fin n), a.1 + d + 1 = b.1 → z * glE n k a b = glE n k a b * z := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      exact hup a b hab
    | succ d ih =>
      intro a b hab
      let c : Fin n := ⟨a.1 + 1, by omega⟩
      have h1 : z * glE n k a c = glE n k a c * z := hup a c rfl
      have h2 : z * glE n k c b = glE n k c b * z := ih c b (by dsimp [c]; omega)
      have hlie := glE_lie_eq (n := n) (k := k) a c c b
      have hba : b ≠ a := by intro h; subst h; omega
      simp only [↓reduceIte, hba, sub_zero] at hlie
      rw [← hlie]
      exact comm_of_lie h1 h2
  have hgt : ∀ d : ℕ, ∀ (a b : Fin n), b.1 + d + 1 = a.1 → z * glE n k a b = glE n k a b * z := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      exact hdn a b hab
    | succ d ih =>
      intro a b hab
      let c : Fin n := ⟨b.1 + 1, by omega⟩
      have h1 : z * glE n k a c = glE n k a c * z := ih a c (by dsimp [c]; omega)
      have h2 : z * glE n k c b = glE n k c b * z := hdn c b rfl
      have hlie := glE_lie_eq (n := n) (k := k) a c c b
      have hba : b ≠ a := by intro h; subst h; omega
      simp only [↓reduceIte, hba, sub_zero] at hlie
      rw [← hlie]
      exact comm_of_lie h1 h2
  intro a b
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact hlt (b.1 - a.1 - 1) a b (by omega)
  · have hab : a = b := Fin.ext h
    subst hab
    exact hdiag a
  · exact hgt (a.1 - b.1 - 1) a b (by omega)

end BasicRelations

section CapelliCentrality

private lemma sum_sign_smul_eq_zero_of_inv {n : ℕ} {M : Type*} [AddCommGroup M]
    (τ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (hτ_sign : ∀ σ, Equiv.Perm.sign (τ σ) = - Equiv.Perm.sign σ)
    (F : Equiv.Perm (Fin n) → M) (hF : ∀ σ, F (τ σ) = F σ) :
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • F σ = 0 := by
  let A : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = 1
  let B : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => Equiv.Perm.sign σ ≠ 1
  have hsplit : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • F σ) =
      (∑ σ ∈ A, (Equiv.Perm.sign σ : ℤ) • F σ) +
      (∑ σ ∈ B, (Equiv.Perm.sign σ : ℤ) • F σ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ => Equiv.Perm.sign σ = 1)]
  rw [hsplit]
  have hA : ∑ σ ∈ A, (Equiv.Perm.sign σ : ℤ) • F σ = ∑ σ ∈ A, F σ := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
    rw [hs]; simp
  have hB : ∑ σ ∈ B, (Equiv.Perm.sign σ : ℤ) • F σ = - ∑ σ ∈ A, F σ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun σ _ => τ.symm σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hne : Equiv.Perm.sign σ ≠ 1 := (Finset.mem_filter.mp hσ).2
      have hneg : Equiv.Perm.sign σ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hne
      have hts := hτ_sign (τ.symm σ)
      rw [Equiv.apply_symm_apply, hneg] at hts
      have hs1 : Equiv.Perm.sign (τ.symm σ) = 1 := neg_inj.mp hts.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩
    · intro σ₁ _ σ₂ _ h; exact τ.symm.injective h
    · intro σ hσ
      have hs1 : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
      have hts : Equiv.Perm.sign (τ σ) ≠ 1 := by
        rw [hτ_sign σ, hs1]; decide
      exact ⟨τ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hts⟩, Equiv.symm_apply_apply τ σ⟩
    · intro σ hσ
      have hne : Equiv.Perm.sign σ ≠ 1 := (Finset.mem_filter.mp hσ).2
      have hneg : Equiv.Perm.sign σ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hne
      rw [hneg]
      have hF' : F σ = F (τ.symm σ) := by
        have := hF (τ.symm σ)
        rwa [Equiv.apply_symm_apply] at this
      rw [hF']
      simp
  rw [hA, hB, add_neg_cancel]

private noncomputable def Tmat {n : ℕ} {k : Type*} [CommRing k]
    (i j : Fin n) (s : ℕ) : Polynomial (Ugl n k) :=
  if i = j then
    Polynomial.X + Polynomial.C (((s : ℕ) : Ugl n k) + glE n k j j)
  else
    Polynomial.C (glE n k i j)

private lemma Tmat_comm_glE {n : ℕ} {k : Type*} [CommRing k]
    (i j a b : Fin n) (s : ℕ) :
    Tmat (n := n) (k := k) i j s * Polynomial.C (glE n k a b) -
      Polynomial.C (glE n k a b) * Tmat (n := n) (k := k) i j s =
    (if j = a then Tmat (n := n) (k := k) i b s else 0) -
      (if i = b then Tmat (n := n) (k := k) a j s else 0) := by
  have hX : Polynomial.X * Polynomial.C (glE n k a b) =
      Polynomial.C (glE n k a b) * Polynomial.X :=
    Polynomial.X_mul_C (glE n k a b)
  have hs : ((s : ℕ) : Ugl n k) * glE n k a b = glE n k a b * ((s : ℕ) : Ugl n k) :=
    Nat.cast_commute s (glE n k a b)
  have hlie := glE_lie_eq (n := n) (k := k) i j a b
  have hlhs : Tmat (n := n) (k := k) i j s * Polynomial.C (glE n k a b) -
      Polynomial.C (glE n k a b) * Tmat (n := n) (k := k) i j s =
      Polynomial.C (glE n k i j * glE n k a b - glE n k a b * glE n k i j) := by
    unfold Tmat
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, add_mul, mul_add, hX, ← Polynomial.C_mul]
      rw [hs, Polynomial.C_add, Polynomial.C_add, Polynomial.C_sub]
      abel
    · simp only [hij, ↓reduceIte, ← Polynomial.C_mul, ← Polynomial.C_sub]
  rw [hlhs, hlie]
  unfold Tmat
  by_cases hja : j = a <;> by_cases hib : i = b
  · subst hja; subst hib
    simp only [↓reduceIte]
    rw [Polynomial.C_add, Polynomial.C_add, Polynomial.C_sub]
    abel
  · subst hja
    have hbi : b ≠ i := Ne.symm hib
    simp only [↓reduceIte, hib, hbi, sub_zero]
  · subst hib
    have hja' : j ≠ a := hja
    have haj : a ≠ j := Ne.symm hja
    simp only [↓reduceIte, hja', haj, zero_sub]
    rw [Polynomial.C_neg]
  · have hbi : b ≠ i := Ne.symm hib
    simp only [hja, hib, hbi, ↓reduceIte, sub_self, map_zero]

private lemma Tmat_adj_comm {n : ℕ} {k : Type*} [CommRing k]
    (r s b : Fin n) (hrs : r ≠ s) (v : ℕ) :
    Tmat (n := n) (k := k) r b (v + 1) * Tmat (n := n) (k := k) s b v =
    Tmat (n := n) (k := k) s b (v + 1) * Tmat (n := n) (k := k) r b v := by
  have hX : ∀ u : Ugl n k, Polynomial.X * Polynomial.C u = Polynomial.C u * Polynomial.X :=
    fun u => Polynomial.X_mul_C u
  unfold Tmat
  by_cases hrb : r = b
  · subst hrb
    have hsb : s ≠ r := Ne.symm hrs
    simp only [↓reduceIte, hsb]
    rw [add_mul, mul_add, hX, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 2
    have hlie := glE_lie_eq (n := n) (k := k) r r s r
    simp only [hrs, ↓reduceIte, zero_sub] at hlie
    have h1 : ((v + 1 : ℕ) : Ugl n k) * glE n k s r =
        glE n k s r * ((v : ℕ) : Ugl n k) + glE n k s r := by
      push_cast
      rw [add_mul, one_mul, Nat.cast_commute]
    rw [add_mul, mul_add, h1]
    have h2 : glE n k r r * glE n k s r = glE n k s r * glE n k r r - glE n k s r := by
      rw [eq_add_of_sub_eq hlie]; abel
    rw [h2]
    abel
  · by_cases hsb : s = b
    · subst hsb
      simp only [hrb, ↓reduceIte]
      rw [mul_add, add_mul, ← hX, ← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 2
      have hlie := glE_lie_eq (n := n) (k := k) r s s s
      have hsr : s ≠ r := Ne.symm hrb
      simp only [↓reduceIte, hsr, sub_zero] at hlie
      have h1 : ((v + 1 : ℕ) : Ugl n k) * glE n k r s =
          glE n k r s * ((v : ℕ) : Ugl n k) + glE n k r s := by
        push_cast
        rw [add_mul, one_mul, Nat.cast_commute]
      rw [mul_add, add_mul, h1]
      have h2 : glE n k r s * glE n k s s = glE n k s s * glE n k r s + glE n k r s := by
        rw [eq_add_of_sub_eq hlie, add_comm]
      rw [h2]
      abel
    · simp only [hrb, hsb, ↓reduceIte, ← Polynomial.C_mul]
      congr 1
      have hlie := glE_lie_eq (n := n) (k := k) r b s b
      have hbs : b ≠ s := Ne.symm hsb
      have hbr : b ≠ r := Ne.symm hrb
      simp only [hbs, hbr, ↓reduceIte, sub_self] at hlie
      exact sub_eq_zero.mp hlie

private lemma list_prod_comm_eq_sum {R : Type*} [Ring R] (l : List R) (c : R) :
    l.prod * c - c * l.prod =
      ∑ idx : Fin l.length,
        (l.take idx.1).prod * (l[idx.1] * c - c * l[idx.1]) * (l.drop (idx.1 + 1)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    dsimp only [List.length_cons]
    rw [List.prod_cons, Fin.sum_univ_succ]
    have hsplit : a * t.prod * c - c * (a * t.prod) =
        (a * c - c * a) * t.prod + a * (t.prod * c - c * t.prod) := by
      noncomm_ring
    rw [hsplit, ih, Finset.mul_sum]
    simp only [Fin.val_zero, List.take_zero, List.prod_nil, one_mul, List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, Fin.val_succ, List.take_succ_cons, List.prod_cons,
      List.getElem_cons_succ, mul_assoc]

private lemma finRange_map_comm_eq_sum {R : Type*} [Ring R] {n : ℕ}
    (f : Fin n → R) (c : R) :
    ((List.finRange n).map f).prod * c - c * ((List.finRange n).map f).prod =
      ∑ idx : Fin n,
        (((List.finRange n).take idx.1).map f).prod *
          (f idx * c - c * f idx) *
        (((List.finRange n).drop (idx.1 + 1)).map f).prod := by
  have h := list_prod_comm_eq_sum ((List.finRange n).map f) c
  rw [h]
  have hlen : ((List.finRange n).map f).length = n := by simp
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun idx => ?_
  simp only [finCongr_apply, List.map_take, List.map_drop, List.getElem_map,
    List.getElem_finRange, Fin.val_cast]
  rfl

private lemma finRange_decomp {n : ℕ} (idx : Fin n) :
    List.finRange n =
      (List.finRange n).take idx.1 ++ [idx] ++ (List.finRange n).drop (idx.1 + 1) := by
  have h1 := (List.take_append_drop idx.1 (List.finRange n)).symm
  have h2 : (List.finRange n).drop idx.1 = idx :: (List.finRange n).drop (idx.1 + 1) := by
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  conv_lhs => rw [h1, h2]
  simp

private lemma capelli_S2_eq_zero {n : ℕ} {k : Type*} [CommRing k] (a b : Fin n) (hne : a ≠ b) :
    ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) •
        ((((List.finRange n).take (σ.symm b).1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
          Tmat (n := n) (k := k) a (σ.symm b) (n - 1 - (σ.symm b).1) *
          (((List.finRange n).drop ((σ.symm b).1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod) = 0 := by
  let F : Equiv.Perm (Fin n) → Polynomial (Ugl n k) := fun σ =>
    ((List.finRange n).map fun j =>
      Tmat (n := n) (k := k) (if σ j = b then a else σ j) j (n - 1 - j.1)).prod
  have hFeq : ∀ σ : Equiv.Perm (Fin n),
      (((List.finRange n).take (σ.symm b).1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
        Tmat (n := n) (k := k) a (σ.symm b) (n - 1 - (σ.symm b).1) *
        (((List.finRange n).drop ((σ.symm b).1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod =
      F σ := by
    intro σ
    dsimp only [F]
    conv_rhs => rw [finRange_decomp (σ.symm b)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, Equiv.apply_symm_apply, ↓reduceIte]
    congr 1
    · congr 2
      refine List.map_congr_left fun j hj => ?_
      have hjne : j ≠ σ.symm b := by
        intro heq
        have hlt : j.1 < (σ.symm b).1 := by
          rcases List.mem_iff_getElem.mp hj with ⟨m, hm, hget⟩
          rw [List.getElem_take, List.getElem_finRange] at hget
          have hval : j.1 = m := congrArg Fin.val hget.symm
          rw [hval]
          simp only [List.length_take, List.length_finRange, lt_min_iff] at hm
          exact hm.1
        rw [heq] at hlt; exact lt_irrefl _ hlt
      have hσj : σ j ≠ b := fun h => hjne (σ.eq_symm_apply.mpr h)
      simp [hσj]
    · congr 1
      refine List.map_congr_left fun j hj => ?_
      have hjne : j ≠ σ.symm b := by
        intro heq
        have hgt : (σ.symm b).1 < j.1 := by
          rcases List.mem_iff_getElem.mp hj with ⟨m, hm, hget⟩
          rw [List.getElem_drop, List.getElem_finRange] at hget
          have hval : j.1 = (σ.symm b).1 + 1 + m := congrArg Fin.val hget.symm
          omega
        rw [heq] at hgt; exact lt_irrefl _ hgt
      have hσj : σ j ≠ b := fun h => hjne (σ.eq_symm_apply.mpr h)
      simp [hσj]
  simp_rw [hFeq]
  apply sum_sign_smul_eq_zero_of_inv (Equiv.mulLeft (Equiv.swap a b))
  · intro σ
    change Equiv.Perm.sign (Equiv.swap a b * σ) = - Equiv.Perm.sign σ
    rw [map_mul, Equiv.Perm.sign_swap hne, neg_one_mul]
  · intro σ
    dsimp only [F]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    have hswap : (if (Equiv.swap a b * σ) j = b then a else (Equiv.swap a b * σ) j) =
        (if σ j = b then a else σ j) := by
      simp only [Equiv.Perm.mul_apply]
      by_cases h1 : σ j = a
      · simp [h1, hne]
      · by_cases h2 : σ j = b
        · simp [h2, hne]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h2]
    change Tmat (n := n) (k := k) (if (Equiv.swap a b * σ) j = b then a else (Equiv.swap a b * σ) j) j (n - 1 - j.1) = _
    rw [hswap]

private lemma capelliDet_comm_adj {n : ℕ} {k : Type*} [CommRing k] (a b : Fin n)
    (hab : a = b ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) :
    capelliDet n k * Polynomial.C (glE n k a b) =
      Polynomial.C (glE n k a b) * capelliDet n k := by
  apply sub_eq_zero.mp
  unfold capelliDet
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) •
        ((List.finRange n).map fun j : Fin n => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
        Polynomial.C (glE n k a b) -
      Polynomial.C (glE n k a b) *
        (Equiv.Perm.sign σ : ℤ) •
        ((List.finRange n).map fun j : Fin n => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod =
      (Equiv.Perm.sign σ : ℤ) •
        ∑ idx : Fin n,
          (((List.finRange n).take idx.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
            ((if idx = a then Tmat (n := n) (k := k) (σ idx) b (n - 1 - idx.1) else 0) -
             (if σ idx = b then Tmat (n := n) (k := k) a idx (n - 1 - idx.1) else 0)) *
          (((List.finRange n).drop (idx.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod := by
    intro σ
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1
    rw [finRange_map_comm_eq_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Tmat_comm_glE]
  change ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) •
        ((List.finRange n).map fun j : Fin n => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
        Polynomial.C (glE n k a b) -
      Polynomial.C (glE n k a b) *
        (Equiv.Perm.sign σ : ℤ) •
        ((List.finRange n).map fun j : Fin n => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod) = 0
  simp_rw [hterm]
  have hsplit : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) •
        ∑ idx : Fin n,
          (((List.finRange n).take idx.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
            ((if idx = a then Tmat (n := n) (k := k) (σ idx) b (n - 1 - idx.1) else 0) -
             (if σ idx = b then Tmat (n := n) (k := k) a idx (n - 1 - idx.1) else 0)) *
          (((List.finRange n).drop (idx.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod =
      (Equiv.Perm.sign σ : ℤ) •
        ((((List.finRange n).take a.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
          Tmat (n := n) (k := k) (σ a) b (n - 1 - a.1) *
          (((List.finRange n).drop (a.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod) -
      (Equiv.Perm.sign σ : ℤ) •
        ((((List.finRange n).take (σ.symm b).1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
          Tmat (n := n) (k := k) a (σ.symm b) (n - 1 - (σ.symm b).1) *
          (((List.finRange n).drop ((σ.symm b).1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod) := by
    intro σ
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, smul_sub]
    congr 2
    · rw [Finset.sum_eq_single a]
      · simp
      · intro idx _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [Finset.sum_eq_single (σ.symm b)]
      · simp
      · intro idx _ hne
        have hne' : σ idx ≠ b := fun h => hne (σ.eq_symm_apply.mpr h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ (σ.symm b)) h
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rcases hab with rfl | hstep | hstep
  · refine sub_eq_zero.mpr (Finset.sum_congr rfl fun σ _ => ?_)
    congr 1
    have hlhs : ∀ idx : Fin n,
        (((List.finRange n).take idx.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
          Tmat (n := n) (k := k) (σ idx) idx (n - 1 - idx.1) *
          (((List.finRange n).drop (idx.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod =
        ((List.finRange n).map fun j : Fin n => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod := by
      intro idx
      conv_rhs => rw [finRange_decomp idx]
      simp [List.map_append, List.prod_append, mul_assoc]
    rw [hlhs a]
    have h2 := hlhs (σ.symm a)
    simp only [Equiv.apply_symm_apply] at h2
    exact h2.symm
  · have hne : a ≠ b := by intro h; subst h; omega
    have hS2 := capelli_S2_eq_zero (n := n) (k := k) a b hne
    have hS1 : ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) •
          ((((List.finRange n).take a.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
            Tmat (n := n) (k := k) (σ a) b (n - 1 - a.1) *
            (((List.finRange n).drop (a.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod) = 0 := by
      let G : Equiv.Perm (Fin n) → Polynomial (Ugl n k) := fun σ =>
        (((List.finRange n).take a.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
          (Tmat (n := n) (k := k) (σ a) b (n - 1 - a.1) *
           Tmat (n := n) (k := k) (σ b) b (n - 1 - b.1)) *
          (((List.finRange n).drop (b.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod
      have hGeq : ∀ σ : Equiv.Perm (Fin n),
          (((List.finRange n).take a.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
            Tmat (n := n) (k := k) (σ a) b (n - 1 - a.1) *
            (((List.finRange n).drop (a.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod =
          G σ := by
        intro σ
        dsimp only [G]
        have hdrop : (List.finRange n).drop (a.1 + 1) = b :: (List.finRange n).drop (b.1 + 1) := by
          rw [hstep, List.drop_eq_getElem_cons (by simp)]
          simp
        rw [hdrop, List.map_cons, List.prod_cons]
        simp only [mul_assoc]
      simp_rw [hGeq]
      apply sum_sign_smul_eq_zero_of_inv (Equiv.mulRight (Equiv.swap a b))
      · intro σ
        change Equiv.Perm.sign (σ * Equiv.swap a b) = - Equiv.Perm.sign σ
        rw [map_mul, Equiv.Perm.sign_swap hne, mul_neg_one]
      · intro σ
        change G (σ * Equiv.swap a b) = G σ
        dsimp only [G]
        have hpref : (((List.finRange n).take a.1).map fun j =>
            Tmat (n := n) (k := k) ((σ * Equiv.swap a b) j) j (n - 1 - j.1)) =
            (((List.finRange n).take a.1).map fun j =>
            Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)) := by
          refine List.map_congr_left fun j hj => ?_
          have hlt : j.1 < a.1 := by
            rcases List.mem_iff_getElem.mp hj with ⟨m, hm, hget⟩
            rw [List.getElem_take, List.getElem_finRange] at hget
            have hval : j.1 = m := congrArg Fin.val hget.symm
            rw [hval]
            simp only [List.length_take, List.length_finRange, lt_min_iff] at hm
            exact hm.1
          have hja : j ≠ a := fun h => by subst h; omega
          have hjb : j ≠ b := fun h => by subst h; omega
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]
        have hsuf : (((List.finRange n).drop (b.1 + 1)).map fun j =>
            Tmat (n := n) (k := k) ((σ * Equiv.swap a b) j) j (n - 1 - j.1)) =
            (((List.finRange n).drop (b.1 + 1)).map fun j =>
            Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)) := by
          refine List.map_congr_left fun j hj => ?_
          have hgt : b.1 < j.1 := by
            rcases List.mem_iff_getElem.mp hj with ⟨m, hm, hget⟩
            rw [List.getElem_drop, List.getElem_finRange] at hget
            have hval : j.1 = b.1 + 1 + m := congrArg Fin.val hget.symm
            omega
          have hja : j ≠ a := fun h => by subst h; omega
          have hjb : j ≠ b := fun h => by subst h; omega
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]
        rw [hpref, hsuf]
        congr 2
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hshift : n - 1 - a.1 = (n - 1 - b.1) + 1 := by have := b.2; omega
        rw [hshift]
        exact Tmat_adj_comm (σ b) (σ a) b (fun h => hne (σ.injective h).symm) (n - 1 - b.1)
    rw [hS1, hS2, sub_self]
  · have hne : a ≠ b := by intro h; subst h; omega
    have hS2 := capelli_S2_eq_zero (n := n) (k := k) a b hne
    have hS1 : ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) •
          ((((List.finRange n).take a.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
            Tmat (n := n) (k := k) (σ a) b (n - 1 - a.1) *
            (((List.finRange n).drop (a.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod) = 0 := by
      let G : Equiv.Perm (Fin n) → Polynomial (Ugl n k) := fun σ =>
        (((List.finRange n).take b.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
          (Tmat (n := n) (k := k) (σ b) b (n - 1 - b.1) *
           Tmat (n := n) (k := k) (σ a) b (n - 1 - a.1)) *
          (((List.finRange n).drop (a.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod
      have hGeq : ∀ σ : Equiv.Perm (Fin n),
          (((List.finRange n).take a.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
            Tmat (n := n) (k := k) (σ a) b (n - 1 - a.1) *
            (((List.finRange n).drop (a.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod =
          G σ := by
        intro σ
        dsimp only [G]
        have htake : (List.finRange n).take a.1 = (List.finRange n).take b.1 ++ [b] := by
          rw [← hstep, List.take_succ_eq_append_getElem (by simp)]
          simp
        rw [htake, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one]
        simp only [mul_assoc]
      simp_rw [hGeq]
      apply sum_sign_smul_eq_zero_of_inv (Equiv.mulRight (Equiv.swap a b))
      · intro σ
        change Equiv.Perm.sign (σ * Equiv.swap a b) = - Equiv.Perm.sign σ
        rw [map_mul, Equiv.Perm.sign_swap hne, mul_neg_one]
      · intro σ
        change G (σ * Equiv.swap a b) = G σ
        dsimp only [G]
        have hpref : (((List.finRange n).take b.1).map fun j =>
            Tmat (n := n) (k := k) ((σ * Equiv.swap a b) j) j (n - 1 - j.1)) =
            (((List.finRange n).take b.1).map fun j =>
            Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)) := by
          refine List.map_congr_left fun j hj => ?_
          have hlt : j.1 < b.1 := by
            rcases List.mem_iff_getElem.mp hj with ⟨m, hm, hget⟩
            rw [List.getElem_take, List.getElem_finRange] at hget
            have hval : j.1 = m := congrArg Fin.val hget.symm
            rw [hval]
            simp only [List.length_take, List.length_finRange, lt_min_iff] at hm
            exact hm.1
          have hja : j ≠ a := fun h => by subst h; omega
          have hjb : j ≠ b := fun h => by subst h; omega
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]
        have hsuf : (((List.finRange n).drop (a.1 + 1)).map fun j =>
            Tmat (n := n) (k := k) ((σ * Equiv.swap a b) j) j (n - 1 - j.1)) =
            (((List.finRange n).drop (a.1 + 1)).map fun j =>
            Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)) := by
          refine List.map_congr_left fun j hj => ?_
          have hgt : a.1 < j.1 := by
            rcases List.mem_iff_getElem.mp hj with ⟨m, hm, hget⟩
            rw [List.getElem_drop, List.getElem_finRange] at hget
            have hval : j.1 = a.1 + 1 + m := congrArg Fin.val hget.symm
            omega
          have hja : j ≠ a := fun h => by subst h; omega
          have hjb : j ≠ b := fun h => by subst h; omega
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]
        rw [hpref, hsuf]
        congr 2
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hshift : n - 1 - b.1 = (n - 1 - a.1) + 1 := by have := a.2; omega
        rw [hshift]
        exact Tmat_adj_comm (σ a) (σ b) b (fun h => hne (σ.injective h)) (n - 1 - a.1)
    rw [hS1, hS2, sub_self]

private lemma capelliCoeff_mem_center (n : ℕ) (k : Type*) [CommRing k] (r : ℕ) :
    capelliCoeff n k r ∈ Subalgebra.center k (Ugl n k) := by
  apply mem_center_of_comm_glE
  apply comm_glE_of_adj
  · intro i
    have h := congrArg (fun P => P.coeff (n - r)) (capelliDet_comm_adj (n := n) (k := k) i i (Or.inl rfl))
    simpa [capelliCoeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] using h
  · intro i j hij
    have h := congrArg (fun P => P.coeff (n - r)) (capelliDet_comm_adj (n := n) (k := k) i j (Or.inr (Or.inl hij)))
    simpa [capelliCoeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] using h
  · intro i j hji
    have h := congrArg (fun P => P.coeff (n - r)) (capelliDet_comm_adj (n := n) (k := k) i j (Or.inr (Or.inr hji)))
    simpa [capelliCoeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] using h

end CapelliCentrality

section HarishChandraProjection

private lemma list_prod_comm_factor {R : Type*} [Ring R] (l : List R) (x : R)
    (hx : ∀ y ∈ l, y * x = x * y) : l.prod * x = x * l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, mul_assoc, ih (fun y hy => hx y (List.mem_cons_of_mem a hy)),
      ← mul_assoc, hx a List.mem_cons_self, mul_assoc]

private lemma capelliTerm_ne_one_coeff_mem_hcKernel {n : ℕ} {k : Type*} [CommRing k]
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) (m : ℕ) :
    (((List.finRange n).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod).coeff m ∈
      hcKernel n k := by
  let S : Finset (Fin n) := Finset.univ.filter fun j => σ j ≠ j
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hσ
    ext j
    by_contra hne
    have hne' : σ j ≠ j := fun h => hne (by simp [h])
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩
    rw [h] at hmem
    exact Finset.notMem_empty j hmem
  let j₀ : Fin n := S.min' hSne
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hSne
  have hj₀_ne : σ j₀ ≠ j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hfix : ∀ j : Fin n, j < j₀ → σ j = j := by
    intro j hj
    by_contra hne
    have hle := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    exact not_lt_of_ge hle hj
  have hj₀_lt : j₀ < σ j₀ := by
    rcases lt_trichotomy j₀ (σ j₀) with h | h | h
    · exact h
    · exact absurd h.symm hj₀_ne
    · exfalso
      have h1 := hfix (σ j₀) h
      exact hj₀_ne (σ.injective h1)
  have hfactor : ((List.finRange n).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod =
      Polynomial.C (glE n k (σ j₀) j₀) *
        ((((List.finRange n).take j₀.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
         (((List.finRange n).drop (j₀.1 + 1)).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod) := by
    conv_lhs => rw [finRange_decomp j₀]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    have hTj₀ : Tmat (n := n) (k := k) (σ j₀) j₀ (n - 1 - j₀.1) = Polynomial.C (glE n k (σ j₀) j₀) := by
      unfold Tmat
      simp [hj₀_ne]
    rw [hTj₀]
    have hcomm : (((List.finRange n).take j₀.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod *
        Polynomial.C (glE n k (σ j₀) j₀) =
        Polynomial.C (glE n k (σ j₀) j₀) *
        (((List.finRange n).take j₀.1).map fun j => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod := by
      apply list_prod_comm_factor
      intro y hy
      rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
      have hlt : j < j₀ := by
        rcases List.mem_iff_getElem.mp hj with ⟨t, ht, hget⟩
        rw [List.getElem_take, List.getElem_finRange] at hget
        have hval : j.1 = t := congrArg Fin.val hget.symm
        rw [Fin.lt_def, hval]
        simp only [List.length_take, List.length_finRange, lt_min_iff] at ht
        exact ht.1
      rw [hfix j hlt]
      have h1 : j ≠ σ j₀ := ne_of_lt (lt_trans hlt hj₀_lt)
      have h2 : j ≠ j₀ := ne_of_lt hlt
      have hc := Tmat_comm_glE (n := n) (k := k) j j (σ j₀) j₀ (n - 1 - j.1)
      simp only [h1, h2, ↓reduceIte, sub_self] at hc
      exact sub_eq_zero.mp hc
    rw [hcomm, mul_assoc]
  rw [hfactor, Polynomial.coeff_C_mul]
  exact Submodule.subset_span (Or.inl ⟨σ j₀, j₀, _, hj₀_lt, rfl⟩)

private lemma mem_hcKernel_mul_left_center {n : ℕ} {k : Type*} [CommRing k]
    {z w : Ugl n k} (hz : z ∈ Subalgebra.center k (Ugl n k)) (hw : w ∈ hcKernel n k) :
    z * w ∈ hcKernel n k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro x (⟨i, j, u, hji, rfl⟩ | ⟨i, j, u, hij, rfl⟩)
    · rw [← mul_assoc, ← (Subalgebra.mem_center_iff.mp hz (glE n k i j)), mul_assoc]
      exact Submodule.subset_span (Or.inl ⟨i, j, z * u, hji, rfl⟩)
    · rw [← mul_assoc]
      exact Submodule.subset_span (Or.inr ⟨i, j, z * u, hij, rfl⟩)
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private lemma mem_hcKernel_mul_right_diag {n : ℕ} {k : Type*} [CommRing k]
    {w : Ugl n k} (a : Fin n) (hw : w ∈ hcKernel n k) :
    w * glE n k a a ∈ hcKernel n k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro x (⟨i, j, u, hji, rfl⟩ | ⟨i, j, u, hij, rfl⟩)
    · rw [mul_assoc]
      exact Submodule.subset_span (Or.inl ⟨i, j, u * glE n k a a, hji, rfl⟩)
    · have hlie := glE_lie_eq (n := n) (k := k) i j a a
      have hcomm : glE n k i j * glE n k a a =
          glE n k a a * glE n k i j +
            ((if j = a then glE n k i a else 0) - (if a = i then glE n k a j else 0)) := by
        rw [eq_add_of_sub_eq hlie, add_comm]
      rw [mul_assoc, hcomm, mul_add, mul_sub, ← mul_assoc]
      refine Submodule.add_mem _ (Submodule.subset_span (Or.inr ⟨i, j, u * glE n k a a, hij, rfl⟩)) ?_
      refine Submodule.sub_mem _ ?_ ?_
      · by_cases hja : j = a
        · subst hja; simp only [↓reduceIte]; exact Submodule.subset_span (Or.inr ⟨i, j, u, hij, rfl⟩)
        · simp only [hja, ↓reduceIte, mul_zero]; exact Submodule.zero_mem _
      · by_cases hai : a = i
        · subst hai; simp only [↓reduceIte]; exact Submodule.subset_span (Or.inr ⟨a, j, u, hij, rfl⟩)
        · simp only [hai, ↓reduceIte, mul_zero]; exact Submodule.zero_mem _
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma mem_hcKernel_mul_right_cartan {n : ℕ} {k : Type*} [CommRing k]
    {w : Ugl n k} (p : MvPolynomial (Fin n) k) (hw : w ∈ hcKernel n k) :
    w * cartanEmbed n k p ∈ hcKernel n k := by
  unfold cartanEmbed
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [← mul_assoc, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ (p.coeff d) ?_
  have hlist : ∀ (l : List (Fin n)),
      w * (l.map fun i => (glE n k i i) ^ d i).prod ∈ hcKernel n k := by
    intro l
    induction l generalizing w with
    | nil => simpa using hw
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc]
      apply ih
      have hpow : ∀ m : ℕ, w * (glE n k a a) ^ m ∈ hcKernel n k := by
        intro m
        induction m with
        | zero => simpa using hw
        | succ m ihm =>
          rw [pow_succ, ← mul_assoc]
          exact mem_hcKernel_mul_right_diag a ihm
      exact hpow (d a)
  exact hlist (List.finRange n)

private lemma list_prod_comm_mul {R : Type*} [Ring R] {n : ℕ}
    (v : Fin n → R) (hv : ∀ i j, Commute (v i) (v j))
    (d₁ d₂ : Fin n →₀ ℕ) :
    ((List.finRange n).map fun i => (v i) ^ d₁ i).prod *
      ((List.finRange n).map fun i => (v i) ^ d₂ i).prod =
    ((List.finRange n).map fun i => (v i) ^ (d₁ + d₂) i).prod := by
  have hcomm_pow : ∀ (l : List (Fin n)) (a : Fin n) (e : ℕ),
      (l.map fun i => (v i) ^ d₁ i).prod * (v a) ^ e =
      (v a) ^ e * (l.map fun i => (v i) ^ d₁ i).prod := by
    intro l a e
    apply list_prod_comm_factor
    intro y hy
    rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
    exact ((hv i a).pow_left (d₁ i)).pow_right e
  have hgen : ∀ l : List (Fin n),
      (l.map fun i => (v i) ^ d₁ i).prod * (l.map fun i => (v i) ^ d₂ i).prod =
      (l.map fun i => (v i) ^ (d₁ + d₂) i).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, Finsupp.add_apply, pow_add]
      calc (v a ^ d₁ a * (t.map fun i => v i ^ d₁ i).prod) *
            (v a ^ d₂ a * (t.map fun i => v i ^ d₂ i).prod)
          = v a ^ d₁ a * ((t.map fun i => v i ^ d₁ i).prod * v a ^ d₂ a) *
            (t.map fun i => v i ^ d₂ i).prod := by simp only [mul_assoc]
        _ = v a ^ d₁ a * (v a ^ d₂ a * (t.map fun i => v i ^ d₁ i).prod) *
            (t.map fun i => v i ^ d₂ i).prod := by rw [hcomm_pow t a (d₂ a)]
        _ = v a ^ d₁ a * v a ^ d₂ a *
            ((t.map fun i => v i ^ d₁ i).prod * (t.map fun i => v i ^ d₂ i).prod) := by
              simp only [mul_assoc]
        _ = v a ^ d₁ a * v a ^ d₂ a * (t.map fun i => v i ^ (d₁ + d₂) i).prod := by
              rw [ih]
        _ = v a ^ d₁ a * v a ^ d₂ a * (t.map fun i => v i ^ d₁ i * v i ^ d₂ i).prod := by
              congr 2; refine List.map_congr_left fun i _ => by simp [pow_add]
  exact hgen (List.finRange n)

private noncomputable def evalComm {R : Type*} {n : ℕ} {k : Type*} [CommRing k] [Ring R]
    [Algebra k R] (v : Fin n → R) (hv : ∀ i j, Commute (v i) (v j)) :
    MvPolynomial (Fin n) k →ₐ[k] R where
  toFun p := ∑ d ∈ p.support, algebraMap k R (p.coeff d) * ((List.finRange n).map fun i => (v i) ^ d i).prod
  map_one' := by
    by_cases h0 : (1 : k) = 0
    · have : Subsingleton k := subsingleton_of_zero_eq_one h0.symm
      have : Subsingleton R := Module.subsingleton k R
      exact Subsingleton.elim _ _
    · have : Nontrivial k := ⟨⟨1, 0, h0⟩⟩
      simp only [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one,
        ↓reduceIte, map_one, one_mul, Finsupp.coe_zero, Pi.zero_apply, pow_zero]
      exact List.prod_eq_one fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  map_mul' p q := by
    have hsum : ∀ (f : MvPolynomial (Fin n) k) (s : Finset (Fin n →₀ ℕ)),
        f.support ⊆ s →
        (∑ d ∈ f.support, algebraMap k R (f.coeff d) * ((List.finRange n).map fun i => (v i) ^ d i).prod) =
        ∑ d ∈ s, algebraMap k R (f.coeff d) * ((List.finRange n).map fun i => (v i) ^ d i).prod := by
      intro f s hs
      refine Finset.sum_subset hs fun d _ hd => ?_
      have hc : f.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      rw [hc, map_zero, zero_mul]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ d₁ d₂ : Fin n →₀ ℕ,
        (algebraMap k R (p.coeff d₁) * ((List.finRange n).map fun i => (v i) ^ d₁ i).prod) *
        (algebraMap k R (q.coeff d₂) * ((List.finRange n).map fun i => (v i) ^ d₂ i).prod) =
        algebraMap k R (p.coeff d₁ * q.coeff d₂) *
          ((List.finRange n).map fun i => (v i) ^ (d₁ + d₂) i).prod := by
      intro d₁ d₂
      rw [map_mul, mul_assoc, ← mul_assoc (((List.finRange n).map _).prod),
        ← Algebra.commutes (q.coeff d₂), mul_assoc (algebraMap k R (q.coeff d₂)),
        list_prod_comm_mul v hv d₁ d₂, ← mul_assoc]
    simp_rw [hterm]
    let S : Finset (Fin n →₀ ℕ) := (p.support ×ˢ q.support).image fun x => x.1 + x.2
    have hsub : (p * q).support ⊆ S := by
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
      obtain ⟨x, hx_ant, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have h1 : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx_ne)
      have h2 : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hx_ne)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_product.mpr ⟨h1, h2⟩, Finset.mem_antidiagonal.mp hx_ant⟩
    rw [hsum (p * q) S hsub]
    have hcoeff : ∀ d ∈ S,
        algebraMap k R ((p * q).coeff d) * ((List.finRange n).map fun i => (v i) ^ d i).prod =
        ∑ x ∈ (p.support ×ˢ q.support).filter (fun x => x.1 + x.2 = d),
          algebraMap k R (p.coeff x.1 * q.coeff x.2) *
            ((List.finRange n).map fun i => (v i) ^ (x.1 + x.2) i).prod := by
      intro d _
      rw [MvPolynomial.coeff_mul]
      have hsub_ant : (Finset.antidiagonal d).filter (fun x => x.1 ∈ p.support ∧ x.2 ∈ q.support) =
          (p.support ×ˢ q.support).filter (fun x => x.1 + x.2 = d) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product]
        tauto
      have hmul_sum : ∑ x ∈ Finset.antidiagonal d, p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ (p.support ×ˢ q.support).filter (fun x => x.1 + x.2 = d), p.coeff x.1 * q.coeff x.2 := by
        rw [← hsub_ant]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx_ant hx => ?_
        simp only [Finset.mem_filter, not_and] at hx
        by_cases h1 : x.1 ∈ p.support
        · have h2 : x.2 ∉ q.support := fun h => hx hx_ant h1 h
          rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
      rw [hmul_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hcoeff]
    rw [← Finset.sum_product']
    exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) _
  map_zero' := by simp
  map_add' p q := by
    let S : Finset (Fin n →₀ ℕ) := p.support ∪ q.support
    have hsum : ∀ (f : MvPolynomial (Fin n) k) (hf : f.support ⊆ S),
        (∑ d ∈ f.support, algebraMap k R (f.coeff d) * ((List.finRange n).map fun i => (v i) ^ d i).prod) =
        ∑ d ∈ S, algebraMap k R (f.coeff d) * ((List.finRange n).map fun i => (v i) ^ d i).prod := by
      intro f hf
      refine Finset.sum_subset hf fun d _ hd => ?_
      rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul]
    rw [hsum (p + q) (MvPolynomial.support_add), hsum p Finset.subset_union_left,
      hsum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_add, map_add, add_mul]
  commutes' c := by
    classical
    change (∑ d ∈ (MvPolynomial.C c : MvPolynomial (Fin n) k).support,
      algebraMap k R ((MvPolynomial.C c : MvPolynomial (Fin n) k).coeff d) *
        ((List.finRange n).map fun i => (v i) ^ d i).prod) = algebraMap k R c
    by_cases hc : c = 0
    · subst hc; simp
    · have hsup : (MvPolynomial.C c : MvPolynomial (Fin n) k).support = {0} := by
        rw [MvPolynomial.support_C, if_neg hc]
      rw [hsup, Finset.sum_singleton, MvPolynomial.coeff_C, if_pos rfl]
      have h1 : ((List.finRange n).map fun i : Fin n => (v i) ^ ((0 : Fin n →₀ ℕ) i)).prod = 1 :=
        List.prod_eq_one fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero]
      rw [h1, mul_one]

private lemma evalComm_X {R : Type*} {n : ℕ} {k : Type*} [CommRing k] [Ring R]
    [Algebra k R] (v : Fin n → R) (hv : ∀ i j, Commute (v i) (v j)) (j : Fin n) :
    evalComm (k := k) v hv (MvPolynomial.X j) = v j := by
  change (∑ d ∈ (MvPolynomial.X j : MvPolynomial (Fin n) k).support,
    algebraMap k R ((MvPolynomial.X j : MvPolynomial (Fin n) k).coeff d) *
      ((List.finRange n).map fun i => (v i) ^ d i).prod) = v j
  by_cases h0 : (1 : k) = 0
  · have : Subsingleton k := subsingleton_of_zero_eq_one h0.symm
    have : Subsingleton R := Module.subsingleton k R
    exact Subsingleton.elim _ _
  · have : Nontrivial k := ⟨⟨1, 0, h0⟩⟩
    rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X, if_pos rfl,
      map_one, one_mul]
    rw [finRange_decomp j]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, Finsupp.single_eq_same, pow_one]
    have h1 : (((List.finRange n).take j.1).map fun i => v i ^ (Finsupp.single j 1) i).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hij : i ≠ j := by
        rcases List.mem_iff_getElem.mp hi with ⟨m, hm, hget⟩
        rw [List.getElem_take, List.getElem_finRange] at hget
        have hval : i.1 = m := congrArg Fin.val hget.symm
        intro h; subst h
        simp only [List.length_take, List.length_finRange, lt_min_iff] at hm
        omega
      rw [Finsupp.single_eq_of_ne hij, pow_zero]
    have h2 : (((List.finRange n).drop (j.1 + 1)).map fun i => v i ^ (Finsupp.single j 1) i).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hij : i ≠ j := by
        rcases List.mem_iff_getElem.mp hi with ⟨m, hm, hget⟩
        rw [List.getElem_drop, List.getElem_finRange] at hget
        have hval : i.1 = j.1 + 1 + m := congrArg Fin.val hget.symm
        intro h; subst h; omega
      rw [Finsupp.single_eq_of_ne hij, pow_zero]
    rw [h1, h2, one_mul, mul_one]

private noncomputable def cartanAlgHom (n : ℕ) (k : Type*) [CommRing k] :
    MvPolynomial (Fin n) k →ₐ[k] Ugl n k :=
  evalComm (fun i : Fin n => glE n k i i) glE_diag_comm

private lemma cartanAlgHom_eq_cartanEmbed (n : ℕ) (k : Type*) [CommRing k]
    (p : MvPolynomial (Fin n) k) :
    cartanAlgHom n k p = cartanEmbed n k p := rfl

private noncomputable def rhoShiftInv (n : ℕ) (k : Type*) [CommRing k] :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval fun i : Fin n =>
    MvPolynomial.X i + MvPolynomial.C ((n - 1 - i.1 : ℕ) : k)

private lemma rhoShiftInv_comp_rhoShift (n : ℕ) (k : Type*) [CommRing k]
    (p : MvPolynomial (Fin n) k) :
    rhoShiftInv n k (rhoShift n k p) = p := by
  have hcomp : (rhoShiftInv n k).comp (rhoShift n k) = AlgHom.id k (MvPolynomial (Fin n) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rhoShiftInv, rhoShift]
  exact AlgHom.congr_fun hcomp p

private lemma coeff_prod_X_add_C_eq_esymm {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) (r : ℕ) (hr : r ≤ n) :
    (∏ i : Fin n, (Polynomial.X + Polynomial.C (v i))).coeff (n - r) =
      MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) R r) := by
  have hgen : ∀ (s : Finset (Fin n)) (m : ℕ), m ≤ s.card →
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (v i))).coeff (s.card - m) =
        ∑ t ∈ s.powersetCard m, ∏ i ∈ t, v i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      simp
    | @insert a s ha ih =>
      intro m hm
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      cases m with
      | zero =>
        simp only [Nat.sub_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
        rw [Polynomial.coeff_X_mul]
        have hdeg : (∏ i ∈ s, (Polynomial.X + Polynomial.C (v i))).natDegree ≤ s.card := by
          calc (∏ i ∈ s, (Polynomial.X + Polynomial.C (v i))).natDegree
              ≤ ∑ i ∈ s, (Polynomial.X + Polynomial.C (v i)).natDegree := Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum (f := fun i => (Polynomial.X + Polynomial.C (v i)).natDegree)
              fun i _ => (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
            _ = s.card := by simp
        have hgt : (∏ i ∈ s, (Polynomial.X + Polynomial.C (v i))).coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg)
        rw [hgt, mul_zero, add_zero]
        simpa using ih 0 (Nat.zero_le _)
      | succ m =>
        rw [Finset.card_insert_of_notMem ha] at hm
        have hms : m ≤ s.card := Nat.le_of_succ_le_succ hm
        have hsub : s.card + 1 - (m + 1) = s.card - m := by omega
        rw [hsub]
        by_cases hms1 : m + 1 ≤ s.card
        · have hsub2 : s.card - m = (s.card - (m + 1)) + 1 := by omega
          rw [hsub2, Polynomial.coeff_X_mul, ih (m + 1) hms1, ← hsub2, ih m hms]
          rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
          · rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h => by
              have h1 : a ∉ t₁ := fun ha' => ha ((Finset.mem_powersetCard.mp ht₁).1 ha')
              have h2 : a ∉ t₂ := fun ha' => ha ((Finset.mem_powersetCard.mp ht₂).1 ha')
              have := congrArg (fun u => Finset.erase u a) h
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t ht => ?_
            have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
            rw [Finset.prod_insert hat]
          · rw [Finset.disjoint_left]
            intro t ht1 ht2
            rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
            exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))
        · have hmeq : m = s.card := by omega
          subst hmeq
          simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_add]
          have hih := ih s.card le_rfl
          simp only [Nat.sub_self] at hih
          rw [hih]
          have hpc : (insert a s).powersetCard (s.card + 1) = {insert a s} := by
            rw [← Finset.card_insert_of_notMem ha, Finset.powersetCard_self]
          rw [hpc, Finset.sum_singleton, Finset.powersetCard_self, Finset.sum_singleton,
            Finset.prod_insert ha]
  have h1 := hgen Finset.univ r (by simpa using hr)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  rw [h1, MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private lemma capelliCoeff_sub_cartan_mem_hcKernel (n : ℕ) (k : Type*) [CommRing k]
    (r : ℕ) (hr : r ≤ n) :
    capelliCoeff n k r - cartanEmbed n k (rhoShiftInv n k (MvPolynomial.esymm (Fin n) k r)) ∈
      hcKernel n k := by
  have hdet : capelliDet n k =
      ((List.finRange n).map fun j : Fin n =>
        Polynomial.X + Polynomial.C (((n - 1 - j.1 : ℕ) : Ugl n k) + glE n k j j)).prod +
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        (Equiv.Perm.sign σ : ℤ) •
          ((List.finRange n).map fun j : Fin n => Tmat (n := n) (k := k) (σ j) j (n - 1 - j.1)).prod := by
    unfold capelliDet
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
    simp [Tmat]
  have hdiag_coeff :
      (((List.finRange n).map fun j : Fin n =>
        Polynomial.X + Polynomial.C (((n - 1 - j.1 : ℕ) : Ugl n k) + glE n k j j)).prod).coeff (n - r) =
      cartanEmbed n k (rhoShiftInv n k (MvPolynomial.esymm (Fin n) k r)) := by
    let Ppoly : Polynomial (MvPolynomial (Fin n) k) :=
      ∏ j : Fin n, (Polynomial.X + Polynomial.C (MvPolynomial.X j + MvPolynomial.C ((n - 1 - j.1 : ℕ) : k)))
    have hmap : Ppoly.map (cartanAlgHom n k).toRingHom =
        ((List.finRange n).map fun j : Fin n =>
          Polynomial.X + Polynomial.C (((n - 1 - j.1 : ℕ) : Ugl n k) + glE n k j j)).prod := by
      dsimp only [Ppoly]
      have hlist : (∏ j : Fin n, (Polynomial.X + Polynomial.C (MvPolynomial.X j + MvPolynomial.C ((n - 1 - j.1 : ℕ) : k)))) =
          ((List.finRange n).map fun j : Fin n =>
            Polynomial.X + Polynomial.C (MvPolynomial.X j + MvPolynomial.C ((n - 1 - j.1 : ℕ) : k))).prod := by
        rw [← List.prod_toFinset _ (List.nodup_finRange n)]
        congr 1; ext j; simp
      rw [hlist]
      have hmap_list : ∀ l : List (Fin n),
          ((l.map fun j : Fin n =>
            Polynomial.X + Polynomial.C (MvPolynomial.X j + MvPolynomial.C ((n - 1 - j.1 : ℕ) : k))).prod).map
            (cartanAlgHom n k).toRingHom =
          (l.map fun j : Fin n =>
            Polynomial.X + Polynomial.C (((n - 1 - j.1 : ℕ) : Ugl n k) + glE n k j j)).prod := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.map_add,
            Polynomial.map_X, Polynomial.map_C, ih]
          congr 1
          apply congrArg (Polynomial.X + ·)
          apply congrArg Polynomial.C
          change cartanAlgHom n k (MvPolynomial.X a + MvPolynomial.C ((n - 1 - a.1 : ℕ) : k)) = _
          rw [map_add, cartanAlgHom, evalComm_X]
          have hC : evalComm (fun i : Fin n => glE n k i i) glE_diag_comm
              (MvPolynomial.C ((n - 1 - a.1 : ℕ) : k)) = ((n - 1 - a.1 : ℕ) : Ugl n k) := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_natCast]
          rw [hC, add_comm]
      exact hmap_list (List.finRange n)
    rw [← hmap, Polynomial.coeff_map, ← cartanAlgHom_eq_cartanEmbed]
    change cartanAlgHom n k (Ppoly.coeff (n - r)) = _
    congr 1
    rw [coeff_prod_X_add_C_eq_esymm _ r hr]
    unfold rhoShiftInv
    simp [MvPolynomial.esymm]
  unfold capelliCoeff
  rw [hdet, Polynomial.coeff_add, hdiag_coeff, add_sub_cancel_left]
  rw [Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [Polynomial.coeff_smul]
  have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
  exact zsmul_mem (capelliTerm_ne_one_coeff_mem_hcKernel σ hne (n - r)) (Equiv.Perm.sign σ : ℤ)

private lemma harishChandraInv_spec (n : ℕ) (k : Type*) [CommRing k]
    (p : MvPolynomial (Fin n) k) (hp : (rhoShift n k p).IsSymmetric) :
    harishChandraInv n k p hp ∈ Subalgebra.center k (Ugl n k) ∧
    harishChandraInv n k p hp - cartanEmbed n k p ∈ hcKernel n k := by
  let q : MvPolynomial (Fin n) k :=
    (MvPolynomial.esymmAlgEquiv (Fin n) k (Fintype.card_fin n)).symm ⟨rhoShift n k p, hp⟩
  have hcomm_cap : ∀ i j : Fin n,
      Commute (capelliCoeff n k (i.1 + 1)) (capelliCoeff n k (j.1 + 1)) := fun i j =>
    (Subalgebra.mem_center_iff.mp (capelliCoeff_mem_center n k (i.1 + 1)) _).symm
  let Φ : MvPolynomial (Fin n) k →ₐ[k] Ugl n k :=
    evalComm (fun r : Fin n => capelliCoeff n k (r.1 + 1)) hcomm_cap
  have hinv_eq : harishChandraInv n k p hp = Φ q := rfl
  have hΦ_center : ∀ f : MvPolynomial (Fin n) k, Φ f ∈ Subalgebra.center k (Ugl n k) := by
    intro f
    change (∑ d ∈ f.support, algebraMap k (Ugl n k) (f.coeff d) *
      ((List.finRange n).map fun r => capelliCoeff n k (r.1 + 1) ^ d r).prod) ∈
      Subalgebra.center k (Ugl n k)
    refine Subalgebra.sum_mem _ fun d _ => ?_
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    have hlist : ∀ l : List (Fin n),
        (l.map fun r => capelliCoeff n k (r.1 + 1) ^ d r).prod ∈ Subalgebra.center k (Ugl n k) := by
      intro l
      induction l with
      | nil => exact Subalgebra.one_mem _
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons]
        exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (capelliCoeff_mem_center n k (a.1 + 1)) _) ih
    exact hlist (List.finRange n)
  let Ψ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun r : Fin n => rhoShiftInv n k (MvPolynomial.esymm (Fin n) k (r.1 + 1))
  have hΦ_mod : ∀ f : MvPolynomial (Fin n) k,
      Φ f - cartanEmbed n k (Ψ f) ∈ hcKernel n k := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have h1 : Φ (MvPolynomial.C c) = algebraMap k (Ugl n k) c := Φ.commutes c
      have h2 : cartanEmbed n k (Ψ (MvPolynomial.C c)) = algebraMap k (Ugl n k) c := by
        rw [← cartanAlgHom_eq_cartanEmbed]
        change cartanAlgHom n k (Ψ (algebraMap k (MvPolynomial (Fin n) k) c)) = _
        rw [AlgHom.commutes, AlgHom.commutes]
      rw [h1, h2, sub_self]
      exact Submodule.zero_mem _
    | add f₁ f₂ h1 h2 =>
      rw [map_add, map_add, ← cartanAlgHom_eq_cartanEmbed, map_add,
        cartanAlgHom_eq_cartanEmbed, cartanAlgHom_eq_cartanEmbed]
      have heq : Φ f₁ + Φ f₂ - (cartanEmbed n k (Ψ f₁) + cartanEmbed n k (Ψ f₂)) =
          (Φ f₁ - cartanEmbed n k (Ψ f₁)) + (Φ f₂ - cartanEmbed n k (Ψ f₂)) := by abel
      rw [heq]
      exact Submodule.add_mem _ h1 h2
    | mul_X f r hf =>
      rw [map_mul, map_mul, ← cartanAlgHom_eq_cartanEmbed, map_mul,
        cartanAlgHom_eq_cartanEmbed, cartanAlgHom_eq_cartanEmbed]
      have hX_Φ : Φ (MvPolynomial.X r) = capelliCoeff n k (r.1 + 1) := evalComm_X _ hcomm_cap r
      have hX_Ψ : Ψ (MvPolynomial.X r) = rhoShiftInv n k (MvPolynomial.esymm (Fin n) k (r.1 + 1)) := by
        simp [Ψ]
      rw [hX_Φ, hX_Ψ]
      have hsplit : Φ f * capelliCoeff n k (r.1 + 1) -
          cartanEmbed n k (Ψ f) * cartanEmbed n k (rhoShiftInv n k (MvPolynomial.esymm (Fin n) k (r.1 + 1))) =
          Φ f * (capelliCoeff n k (r.1 + 1) - cartanEmbed n k (rhoShiftInv n k (MvPolynomial.esymm (Fin n) k (r.1 + 1)))) +
          (Φ f - cartanEmbed n k (Ψ f)) * cartanEmbed n k (rhoShiftInv n k (MvPolynomial.esymm (Fin n) k (r.1 + 1))) := by
        noncomm_ring
      rw [hsplit]
      refine Submodule.add_mem _ ?_ ?_
      · exact mem_hcKernel_mul_left_center (hΦ_center f)
          (capelliCoeff_sub_cartan_mem_hcKernel n k (r.1 + 1) r.2)
      · exact mem_hcKernel_mul_right_cartan _ hf
  have hΨq : Ψ q = p := by
    have hcomp : Ψ = (rhoShiftInv n k).comp (MvPolynomial.aeval fun r : Fin n => MvPolynomial.esymm (Fin n) k (r.1 + 1)) := by
      apply MvPolynomial.algHom_ext
      intro r
      simp [Ψ]
    rw [hcomp, AlgHom.comp_apply]
    have hq : MvPolynomial.aeval (fun r : Fin n => MvPolynomial.esymm (Fin n) k (r.1 + 1)) q =
        rhoShift n k p := by
      have h1 := (MvPolynomial.esymmAlgEquiv (Fin n) k (Fintype.card_fin n)).apply_symm_apply
        ⟨rhoShift n k p, hp⟩
      have h2 := congrArg Subtype.val h1
      rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at h2
      exact h2
    rw [hq, rhoShiftInv_comp_rhoShift]
  refine ⟨?_, ?_⟩
  · rw [hinv_eq]; exact hΦ_center q
  · rw [hinv_eq, ← hΨq]; exact hΦ_mod q

end HarishChandraProjection

section UniquenessFermionRep

private def fermSign {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  (-1 : ℤ) ^ (S.filter fun t => t < i).card

private lemma fermSign_mul_self {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    fermSign S i * fermSign S i = 1 := by
  unfold fermSign
  rw [← mul_pow]
  norm_num

private lemma fermSign_insert_of_lt {n : ℕ} (S : Finset (Fin n)) {i j : Fin n}
    (hij : i < j) (hi : i ∉ S) :
    fermSign (insert i S) j = - fermSign S j := by
  unfold fermSign
  rw [Finset.filter_insert, if_pos hij, Finset.card_insert_of_notMem (by simp [hi]), pow_succ]
  ring

private lemma fermSign_insert_of_gt {n : ℕ} (S : Finset (Fin n)) {i j : Fin n}
    (hji : j < i) :
    fermSign (insert i S) j = fermSign S j := by
  unfold fermSign
  rw [Finset.filter_insert, if_neg (not_lt_of_gt hji)]

private lemma fermSign_erase_of_lt {n : ℕ} (S : Finset (Fin n)) {i j : Fin n}
    (hij : i < j) (hi : i ∈ S) :
    fermSign (S.erase i) j = - fermSign S j := by
  have h := fermSign_insert_of_lt (S.erase i) hij (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  linarith

private lemma fermSign_erase_of_gt {n : ℕ} (S : Finset (Fin n)) {i j : Fin n}
    (hji : j < i) :
    fermSign (S.erase i) j = fermSign S j := by
  by_cases hi : i ∈ S
  · have h := fermSign_insert_of_gt (S.erase i) hji
    rw [Finset.insert_erase hi] at h
    exact h.symm
  · rw [Finset.erase_eq_of_notMem hi]

private def cDag {n : ℕ} {k : Type*} [CommRing k] (i : Fin n) :
    Module.End k (Finset (Fin n) → k) where
  toFun f S := if i ∈ S then (fermSign S i : k) * f (S.erase i) else 0
  map_add' f g := by funext S; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by funext S; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private def cAnn {n : ℕ} {k : Type*} [CommRing k] (j : Fin n) :
    Module.End k (Finset (Fin n) → k) where
  toFun f S := if j ∉ S then (fermSign S j : k) * f (insert j S) else 0
  map_add' f g := by funext S; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by funext S; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma cDag_anticomm {n : ℕ} {k : Type*} [CommRing k] (i j : Fin n) :
    cDag (k := k) i * cDag (k := k) j + cDag (k := k) j * cDag (k := k) i = 0 := by
  apply LinearMap.ext; intro f; funext S
  change (if i ∈ S then (fermSign S i : k) * (if j ∈ S.erase i then (fermSign (S.erase i) j : k) * f ((S.erase i).erase j) else 0) else 0) +
    (if j ∈ S then (fermSign S j : k) * (if i ∈ S.erase j then (fermSign (S.erase j) i : k) * f ((S.erase j).erase i) else 0) else 0) = 0
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := ne_of_lt hij
      have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
      have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', Finset.erase_right_comm,
        fermSign_erase_of_lt S hij hi, fermSign_erase_of_gt S hij]
      push_cast; ring
    · simp [hi]
    · have hne : j ≠ i := ne_of_lt hji
      have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hne, hj⟩
      have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hne.symm, hi⟩
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', Finset.erase_right_comm,
        fermSign_erase_of_gt S hji, fermSign_erase_of_lt S hji hj]
      push_cast; ring
  · have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    rw [if_pos hi, if_neg hj', if_neg hj]; ring
  · have hi' : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    rw [if_neg hi, if_pos hj, if_neg hi']; ring
  · simp [hi, hj]

private lemma cAnn_anticomm {n : ℕ} {k : Type*} [CommRing k] (i j : Fin n) :
    cAnn (k := k) i * cAnn (k := k) j + cAnn (k := k) j * cAnn (k := k) i = 0 := by
  apply LinearMap.ext; intro f; funext S
  change (if i ∉ S then (fermSign S i : k) * (if j ∉ insert i S then (fermSign (insert i S) j : k) * f (insert j (insert i S)) else 0) else 0) +
    (if j ∉ S then (fermSign S j : k) * (if i ∉ insert j S then (fermSign (insert j S) i : k) * f (insert i (insert j S)) else 0) else 0) = 0
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := ne_of_lt hij
      have hj' : j ∉ insert i S := by simp [hne.symm, hj]
      have hi' : i ∉ insert j S := by simp [hne, hi]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', Finset.insert_comm,
        fermSign_insert_of_lt S hij hi, fermSign_insert_of_gt S hij]
      push_cast; ring
    · simp [hi]
    · have hne : j ≠ i := ne_of_lt hji
      have hj' : j ∉ insert i S := by simp [hne, hj]
      have hi' : i ∉ insert j S := by simp [hne.symm, hi]
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', Finset.insert_comm,
        fermSign_insert_of_gt S hji, fermSign_insert_of_lt S hji hj]
      push_cast; ring

private lemma cDag_cAnn_anticomm {n : ℕ} {k : Type*} [CommRing k] (i j : Fin n) :
    cDag (k := k) i * cAnn (k := k) j + cAnn (k := k) j * cDag (k := k) i =
      if i = j then 1 else 0 := by
  apply LinearMap.ext; intro f; funext S
  change (if i ∈ S then (fermSign S i : k) * (if j ∉ S.erase i then (fermSign (S.erase i) j : k) * f (insert j (S.erase i)) else 0) else 0) +
    (if j ∉ S then (fermSign S j : k) * (if i ∈ insert j S then (fermSign (insert j S) i : k) * f ((insert j S).erase i) else 0) else 0) =
    (if i = j then (1 : Module.End k (Finset (Fin n) → k)) else 0) f S
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    change _ = f S
    by_cases hi : i ∈ S
    · have hi' : i ∉ S.erase i := Finset.notMem_erase i S
      have hferm : fermSign (S.erase i) i = fermSign S i := by
        unfold fermSign
        congr 2
        ext t; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, ht⟩, hlt⟩ => ⟨ht, hlt⟩, fun ⟨ht, hlt⟩ => ⟨⟨ne_of_lt hlt, ht⟩, hlt⟩⟩
      rw [if_pos hi, if_pos hi', if_neg (not_not.mpr hi), add_zero, Finset.insert_erase hi, hferm,
        ← mul_assoc]
      have hsq : (fermSign S i : k) * (fermSign S i : k) = 1 := by
        rw [← Int.cast_mul, fermSign_mul_self, Int.cast_one]
      rw [hsq, one_mul]
    · have hi' : i ∈ insert i S := Finset.mem_insert_self i S
      have hferm : fermSign (insert i S) i = fermSign S i := by
        unfold fermSign
        congr 2
        ext t; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨ht, hlt⟩ => ⟨ht.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨ht, hlt⟩ => ⟨Or.inr ht, hlt⟩⟩
      rw [if_neg hi, if_pos hi, if_pos hi', zero_add, Finset.erase_insert hi, hferm, ← mul_assoc]
      have hsq : (fermSign S i : k) * (fermSign S i : k) = 1 := by
        rw [← Int.cast_mul, fermSign_mul_self, Int.cast_one]
      rw [hsq, one_mul]
  · rw [if_neg hij]
    change _ = 0
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
      rw [if_pos hi, if_neg (not_not.mpr hj'), if_neg (not_not.mpr hj)]; ring
    · have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hi' : i ∈ insert j S := Finset.mem_insert_of_mem hi
      have hset : insert j (S.erase i) = (insert j S).erase i := by
        ext t; simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hti, htS⟩)
          · exact ⟨Ne.symm hij, Or.inl rfl⟩
          · exact ⟨hti, Or.inr htS⟩
        · rintro ⟨hti, rfl | htS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hti, htS⟩
      rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', hset]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [fermSign_erase_of_lt S hlt hi, fermSign_insert_of_gt S hlt]
        push_cast; ring
      · rw [fermSign_erase_of_gt S hgt, fermSign_insert_of_lt S hgt hj]
        push_cast; ring
    · rw [if_neg hi, if_neg (not_not.mpr hj)]; ring
    · have hi' : i ∉ insert j S := by simp [hij, hi]
      rw [if_neg hi, if_pos hj, if_neg hi']; ring

private def fermE {n : ℕ} {k : Type*} [CommRing k] (i j : Fin n) :
    Module.End k (Finset (Fin n) → k) :=
  cDag i * cAnn j

private lemma fermE_lie {n : ℕ} {k : Type*} [CommRing k] (i j a b : Fin n) :
    fermE (k := k) i j * fermE (k := k) a b - fermE (k := k) a b * fermE (k := k) i j =
      (if j = a then fermE (k := k) i b else 0) - (if b = i then fermE (k := k) a j else 0) := by
  unfold fermE
  let δaj : Module.End k (Finset (Fin n) → k) := if a = j then 1 else 0
  let δib : Module.End k (Finset (Fin n) → k) := if i = b then 1 else 0
  have h1 : cAnn (k := k) j * cDag (k := k) a = δaj - cDag (k := k) a * cAnn (k := k) j :=
    eq_sub_of_add_eq' (cDag_cAnn_anticomm a j)
  have h2 : cAnn (k := k) b * cDag (k := k) i = δib - cDag (k := k) i * cAnn (k := k) b :=
    eq_sub_of_add_eq' (cDag_cAnn_anticomm i b)
  have h3 : cDag (k := k) i * cDag (k := k) a = - (cDag (k := k) a * cDag (k := k) i) :=
    eq_neg_of_add_eq_zero_left (cDag_anticomm i a)
  have h4 : cAnn (k := k) j * cAnn (k := k) b = - (cAnn (k := k) b * cAnn (k := k) j) :=
    eq_neg_of_add_eq_zero_left (cAnn_anticomm j b)
  have hL : cDag (k := k) i * cAnn (k := k) j * (cDag (k := k) a * cAnn (k := k) b) =
      cDag (k := k) i * δaj * cAnn (k := k) b -
      cDag (k := k) i * cDag (k := k) a * (cAnn (k := k) j * cAnn (k := k) b) := by
    calc cDag i * cAnn j * (cDag a * cAnn b)
        = cDag i * (cAnn j * cDag a) * cAnn b := by simp only [mul_assoc]
      _ = cDag i * (δaj - cDag a * cAnn j) * cAnn b := by rw [h1]
      _ = cDag i * δaj * cAnn b - cDag i * cDag a * (cAnn j * cAnn b) := by simp only [mul_sub, sub_mul, mul_assoc]
  have hR : cDag (k := k) a * cAnn (k := k) b * (cDag (k := k) i * cAnn (k := k) j) =
      cDag (k := k) a * δib * cAnn (k := k) j -
      cDag (k := k) a * cDag (k := k) i * (cAnn (k := k) b * cAnn (k := k) j) := by
    calc cDag a * cAnn b * (cDag i * cAnn j)
        = cDag a * (cAnn b * cDag i) * cAnn j := by simp only [mul_assoc]
      _ = cDag a * (δib - cDag i * cAnn b) * cAnn j := by rw [h2]
      _ = cDag a * δib * cAnn j - cDag a * cDag i * (cAnn b * cAnn j) := by simp only [mul_sub, sub_mul, mul_assoc]
  rw [hL, hR, h3, h4]
  have hcancel : - (cDag (k := k) a * cDag (k := k) i) * (- (cAnn (k := k) b * cAnn (k := k) j)) =
      cDag (k := k) a * cDag (k := k) i * (cAnn (k := k) b * cAnn (k := k) j) := by
    exact neg_mul_neg (cDag (k := k) a * cDag (k := k) i) (cAnn (k := k) b * cAnn (k := k) j)
  rw [hcancel]
  have hsub : (cDag (k := k) i * δaj * cAnn (k := k) b -
      cDag (k := k) a * cDag (k := k) i * (cAnn (k := k) b * cAnn (k := k) j)) -
      (cDag (k := k) a * δib * cAnn (k := k) j -
      cDag (k := k) a * cDag (k := k) i * (cAnn (k := k) b * cAnn (k := k) j)) =
      cDag (k := k) i * δaj * cAnn (k := k) b - cDag (k := k) a * δib * cAnn (k := k) j := by
    abel
  rw [hsub]
  dsimp only [δaj, δib]
  congr 1
  · by_cases h : j = a
    · subst h; simp
    · have h' : a ≠ j := Ne.symm h
      simp [h, h']
  · by_cases h : b = i
    · subst h; simp
    · have h' : i ≠ b := Ne.symm h
      simp [h, h']

private def slotOp {n M : ℕ} {k : Type*} [CommRing k] (m : Fin M)
    (T : Module.End k (Finset (Fin n) → k)) :
    Module.End k ((Fin M → Finset (Fin n)) → k) where
  toFun f S := T (fun s => f (Function.update S m s)) (S m)
  map_add' f g := by
    funext S
    change T ((fun s => f (Function.update S m s)) + (fun s => g (Function.update S m s))) (S m) = _
    rw [map_add]; rfl
  map_smul' c f := by
    funext S
    change T (c • fun s => f (Function.update S m s)) (S m) = _
    rw [map_smul]; rfl

private lemma slotOp_mul_same {n M : ℕ} {k : Type*} [CommRing k] (m : Fin M)
    (T₁ T₂ : Module.End k (Finset (Fin n) → k)) :
    slotOp m T₁ * slotOp m T₂ = slotOp m (T₁ * T₂) := by
  apply LinearMap.ext; intro f; funext S
  change T₁ (fun s => T₂ (fun s' => f (Function.update (Function.update S m s) m s'))
      (Function.update S m s m)) (S m) =
    T₁ (T₂ (fun s' => f (Function.update S m s'))) (S m)
  refine congrArg (fun g => T₁ g (S m)) ?_
  funext s
  simp only [Function.update_self, Function.update_idem]

private lemma slotOp_comm_of_ne {n M : ℕ} {k : Type*} [CommRing k] {m₁ m₂ : Fin M}
    (hm : m₁ ≠ m₂) (i j a b : Fin n) :
    slotOp m₁ (fermE (k := k) i j) * slotOp m₂ (fermE (k := k) a b) =
      slotOp m₂ (fermE (k := k) a b) * slotOp m₁ (fermE (k := k) i j) := by
  have hupd : ∀ (S : Fin M → Finset (Fin n)) (s₁ s₂ : Finset (Fin n)),
      Function.update (Function.update S m₁ s₁) m₂ s₂ =
      Function.update (Function.update S m₂ s₂) m₁ s₁ := fun S s₁ s₂ =>
    Function.update_comm hm s₁ s₂ S
  apply LinearMap.ext; intro f; funext S
  change (fermE (k := k) i j (fun s₁ => fermE (k := k) a b
      (fun s₂ => f (Function.update (Function.update S m₁ s₁) m₂ s₂)) (Function.update S m₁ s₁ m₂))) (S m₁) =
    (fermE (k := k) a b (fun s₂ => fermE (k := k) i j
      (fun s₁ => f (Function.update (Function.update S m₂ s₂) m₁ s₁)) (Function.update S m₂ s₂ m₁))) (S m₂)
  simp only [Function.update_of_ne hm.symm, Function.update_of_ne hm, fermE, Module.End.mul_apply,
    cDag, cAnn, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> first | (rw [hupd]; ring) | simp

private def tensorE {n M : ℕ} {k : Type*} [CommRing k] (i j : Fin n) :
    Module.End k ((Fin M → Finset (Fin n)) → k) :=
  ∑ m : Fin M, slotOp m (fermE (k := k) i j)

private lemma tensorE_lie {n M : ℕ} {k : Type*} [CommRing k] (i j a b : Fin n) :
    tensorE (M := M) (k := k) i j * tensorE (M := M) (k := k) a b -
      tensorE (M := M) (k := k) a b * tensorE (M := M) (k := k) i j =
    (if j = a then tensorE (M := M) (k := k) i b else 0) -
      (if b = i then tensorE (M := M) (k := k) a j else 0) := by
  unfold tensorE
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hswap : (∑ m₁ : Fin M, ∑ m₂ : Fin M, slotOp m₁ (fermE (k := k) a b) * slotOp m₂ (fermE (k := k) i j)) =
      ∑ m₁ : Fin M, ∑ m₂ : Fin M, slotOp m₂ (fermE (k := k) a b) * slotOp m₁ (fermE (k := k) i j) :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  have hterm : ∀ m₁ : Fin M,
      (∑ m₂ : Fin M, slotOp m₁ (fermE (k := k) i j) * slotOp m₂ (fermE (k := k) a b)) -
      (∑ m₂ : Fin M, slotOp m₂ (fermE (k := k) a b) * slotOp m₁ (fermE (k := k) i j)) =
      slotOp m₁ ((if j = a then fermE (k := k) i b else 0) -
                 (if b = i then fermE (k := k) a j else 0)) := by
    intro m₁
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m₁]
    · rw [slotOp_mul_same, slotOp_mul_same, ← fermE_lie]
      apply LinearMap.ext; intro f; funext S; rfl
    · intro m₂ _ hne
      rw [slotOp_comm_of_ne hne.symm, sub_self]
    · intro h; exact absurd (Finset.mem_univ m₁) h
  simp_rw [hterm]
  apply LinearMap.ext; intro f; funext S
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, Finset.sum_apply, Pi.sub_apply]
  have hL : (∑ m : Fin M, ((if j = a then fermE (k := k) i b else 0) - (if b = i then fermE (k := k) a j else 0))
      (fun s => f (Function.update S m s)) (S m)) =
      (∑ m : Fin M, (if j = a then fermE (k := k) i b else 0) (fun s => f (Function.update S m s)) (S m)) -
      (∑ m : Fin M, (if b = i then fermE (k := k) a j else 0) (fun s => f (Function.update S m s)) (S m)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => rfl
  change (∑ m : Fin M, ((if j = a then fermE (k := k) i b else 0) - (if b = i then fermE (k := k) a j else 0))
      (fun s => f (Function.update S m s)) (S m)) = _
  rw [hL]
  congr 1
  · split_ifs <;> simp [slotOp]
  · split_ifs <;> simp [slotOp]

private noncomputable def tensorRep (n M : ℕ) (k : Type*) [CommRing k] :
    Ugl n k →ₐ[k] Module.End k ((Fin M → Finset (Fin n)) → k) := by
  let ρ : Matrix (Fin n) (Fin n) k →ₗ⁅k⁆ Module.End k ((Fin M → Finset (Fin n)) → k) :=
    { toFun := fun A => ∑ i : Fin n, ∑ j : Fin n, A i j • tensorE (M := M) (k := k) i j
      map_add' := fun A B => by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
      map_lie' := fun {A B} => by
        change (∑ i, ∑ j, (A * B - B * A) i j • tensorE (M := M) (k := k) i j) =
          (∑ i, ∑ j, A i j • tensorE (M := M) (k := k) i j) *
            (∑ a, ∑ b, B a b • tensorE (M := M) (k := k) a b) -
          (∑ a, ∑ b, B a b • tensorE (M := M) (k := k) a b) *
            (∑ i, ∑ j, A i j • tensorE (M := M) (k := k) i j)
        have hR : (∑ i, ∑ j, A i j • tensorE (M := M) (k := k) i j) *
            (∑ a, ∑ b, B a b • tensorE (M := M) (k := k) a b) -
          (∑ a, ∑ b, B a b • tensorE (M := M) (k := k) a b) *
            (∑ i, ∑ j, A i j • tensorE (M := M) (k := k) i j) =
          ∑ i, ∑ j, ∑ a, ∑ b, (A i j * B a b) •
            (tensorE (M := M) (k := k) i j * tensorE (M := M) (k := k) a b -
             tensorE (M := M) (k := k) a b * tensorE (M := M) (k := k) i j) := by
          have hP1 : (∑ i : Fin n, ∑ j : Fin n, A i j • tensorE (M := M) (k := k) i j) *
              (∑ a : Fin n, ∑ b : Fin n, B a b • tensorE (M := M) (k := k) a b) =
              ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                (A i j * B a b) • (tensorE (M := M) (k := k) i j * tensorE (M := M) (k := k) a b) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [smul_mul_assoc, Finset.mul_sum, mul_smul_comm, smul_smul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
          have hP2 : (∑ a : Fin n, ∑ b : Fin n, B a b • tensorE (M := M) (k := k) a b) *
              (∑ i : Fin n, ∑ j : Fin n, A i j • tensorE (M := M) (k := k) i j) =
              ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                (A i j * B a b) • (tensorE (M := M) (k := k) a b * tensorE (M := M) (k := k) i j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Finset.sum_mul, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
          rw [hP1, hP2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          exact (smul_sub (A i j * B a b) _ _).symm
        rw [hR]
        simp_rw [tensorE_lie, smul_sub, Finset.sum_sub_distrib]
        have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            (A i j * B a b) • (if j = a then tensorE (M := M) (k := k) i b else 0)) =
            ∑ i : Fin n, ∑ b : Fin n, ((A * B) i b) • tensorE (M := M) (k := k) i b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ j : Fin n,
              (∑ a : Fin n, ∑ b : Fin n,
                (A i j * B a b) • (if j = a then tensorE (M := M) (k := k) i b else 0)) =
              ∑ b : Fin n, (A i j * B j b) • tensorE (M := M) (k := k) i b := by
            intro j
            rw [Finset.sum_eq_single j]
            · simp
            · intro a _ hne
              refine Finset.sum_eq_zero fun b _ => ?_
              simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ j) h
          simp_rw [hinner]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_smul, Matrix.mul_apply]
        have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            (A i j * B a b) • (if b = i then tensorE (M := M) (k := k) a j else 0)) =
            ∑ a : Fin n, ∑ j : Fin n, ((B * A) a j) • tensorE (M := M) (k := k) a j := by
          have hinner : ∀ i j a : Fin n,
              (∑ b : Fin n,
                (A i j * B a b) • (if b = i then tensorE (M := M) (k := k) a j else 0)) =
              (B a i * A i j) • tensorE (M := M) (k := k) a j := by
            intro i j a
            rw [Finset.sum_eq_single i]
            · simp [mul_comm]
            · intro b _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ i) h
          simp_rw [hinner]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext j
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_smul, Matrix.mul_apply]
        rw [h1, h2]
        change (∑ i : Fin n, ∑ j : Fin n, ((A * B) i j - (B * A) i j) • tensorE (M := M) (k := k) i j) = _
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact sub_smul ((A * B) i j) ((B * A) i j) (tensorE (M := M) (k := k) i j) }
  exact UniversalEnvelopingAlgebra.lift k ρ

private lemma tensorRep_glE {n M : ℕ} {k : Type*} [CommRing k] (i j : Fin n) :
    tensorRep n M k (glE n k i j) = tensorE (M := M) (k := k) i j := by
  unfold tensorRep glE
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change ∑ a : Fin n, ∑ b : Fin n, Matrix.single i j (1 : k) a b • tensorE (M := M) (k := k) a b = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne; rw [Matrix.single_apply, if_neg (fun h => hne h.2.symm), zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ hne
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.single_apply, if_neg (fun h => hne h.1.symm), zero_smul]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma eval_eq_zero_of_cartan_mem_hcKernel {n : ℕ} {k : Type*} [CommRing k]
    (p : MvPolynomial (Fin n) k) (hp : cartanEmbed n k p ∈ hcKernel n k)
    (lam : Fin n → ℕ) (hlam : ∀ i j : Fin n, i ≤ j → lam j ≤ lam i) :
    MvPolynomial.eval (fun i => (lam i : k)) p = 0 := by
  let M : ℕ := if hn : 0 < n then lam ⟨0, hn⟩ else 0
  let r : Fin M → ℕ := fun m => (Finset.univ.filter fun i : Fin n => m.1 < lam i).card
  have hr_iff : ∀ (m : Fin M) (i : Fin n), i.1 < r m ↔ m.1 < lam i := by
    intro m i
    dsimp only [r]
    constructor
    · intro hlt
      by_contra hge
      have hsub : (Finset.univ.filter fun j : Fin n => m.1 < lam j) ⊆
          Finset.univ.filter fun j : Fin n => j.1 < i.1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hij
        have hle : i ≤ j := Fin.le_def.mpr (not_lt.mp hij)
        have := hlam i j hle
        omega
      have hcard := Finset.card_le_card hsub
      have hcard2 : (Finset.univ.filter fun j : Fin n => j.1 < i.1).card = i.1 := by
        have hbi : Finset.card (Finset.univ.filter fun j : Fin n => j.1 < i.1) =
            Finset.card (Finset.range i.1) := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro t ht
            have htn : t < n := lt_trans (Finset.mem_range.mp ht) i.2
            exact ⟨⟨t, htn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩
        rw [hbi, Finset.card_range]
      omega
    · intro hlt
      have hsub : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1) ⊆
          Finset.univ.filter fun j : Fin n => m.1 < lam j := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have := hlam j i (Fin.le_def.mpr hj)
        omega
      have hcard := Finset.card_le_card hsub
      have hcard2 : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1).card = i.1 + 1 := by
        have hbi : Finset.card (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1) =
            Finset.card (Finset.range (i.1 + 1)) := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro t ht
            have htn : t < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) i.2
            exact ⟨⟨t, htn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)⟩, rfl⟩
        rw [hbi, Finset.card_range]
      omega
  have hcount : ∀ i : Fin n, (Finset.univ.filter fun m : Fin M => i.1 < r m).card = lam i := by
    intro i
    have hle : lam i ≤ M := by
      dsimp only [M]
      have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
      rw [dif_pos hn]
      exact hlam ⟨0, hn⟩ i (Fin.le_def.mpr (Nat.zero_le _))
    have hbi : (Finset.univ.filter fun m : Fin M => i.1 < r m).card = (Finset.range (lam i)).card := by
      refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr_iff] at hm
        exact Finset.mem_range.mpr hm
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro t ht
        have htM : t < M := lt_of_lt_of_le (Finset.mem_range.mp ht) hle
        exact ⟨⟨t, htM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr_iff ⟨t, htM⟩ i).mpr (Finset.mem_range.mp ht)⟩, rfl⟩
    rw [hbi, Finset.card_range]
  let S₀ : Fin M → Finset (Fin n) := fun m => Finset.univ.filter fun t => t.1 < r m
  let v₀ : (Fin M → Finset (Fin n)) → k := fun S => if S = S₀ then 1 else 0
  have hup : ∀ (i j : Fin n), i < j → tensorRep n M k (glE n k i j) v₀ = 0 := by
    intro i j hij
    rw [tensorRep_glE]
    funext S
    simp only [tensorE, LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    change (if i ∈ S m then (fermSign (S m) i : k) *
        (if j ∉ (S m).erase i then (fermSign ((S m).erase i) j : k) *
          v₀ (Function.update S m (insert j ((S m).erase i))) else 0) else 0) = 0
    by_cases hi : i ∈ S m
    · rw [if_pos hi]
      by_cases hj : j ∉ (S m).erase i
      · rw [if_pos hj]
        suffices hne : Function.update S m (insert j ((S m).erase i)) ≠ S₀ by
          simp [v₀, hne]
        intro heq
        have hm := congrFun heq m
        rw [Function.update_self] at hm
        have hj_in : j ∈ S₀ m := hm ▸ Finset.mem_insert_self j _
        have hi_in : i ∈ S₀ m := by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj_in ⊢
          exact lt_trans hij hj_in
        rw [← hm] at hi_in
        simp [ne_of_lt hij] at hi_in
      · rw [if_neg hj, mul_zero]
    · rw [if_neg hi]
  have hdn : ∀ (i j : Fin n), j < i → ∀ w, tensorRep n M k (glE n k i j) w S₀ = 0 := by
    intro i j hji w
    rw [tensorRep_glE]
    simp only [tensorE, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    change (if i ∈ S₀ m then (fermSign (S₀ m) i : k) *
        (if j ∉ (S₀ m).erase i then (fermSign ((S₀ m).erase i) j : k) *
          w (Function.update S₀ m (insert j ((S₀ m).erase i))) else 0) else 0) = 0
    by_cases hi : i ∈ S₀ m
    · rw [if_pos hi]
      by_cases hj : j ∉ (S₀ m).erase i
      · exfalso
        apply hj
        refine Finset.mem_erase.mpr ⟨ne_of_lt hji, ?_⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact lt_trans hji hi
      · rw [if_neg hj, mul_zero]
    · rw [if_neg hi]
  have hkern : ∀ z ∈ hcKernel n k, tensorRep n M k z v₀ S₀ = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro x (⟨i, j, u, hji, rfl⟩ | ⟨i, j, u, hij, rfl⟩)
      · rw [map_mul, Module.End.mul_apply]
        exact hdn i j hji _
      · rw [map_mul, Module.End.mul_apply, hup i j hij, map_zero]; rfl
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  have hdiag : ∀ i : Fin n, tensorRep n M k (glE n k i i) v₀ = (lam i : k) • v₀ := by
    intro i
    rw [tensorRep_glE]
    funext S
    simp only [tensorE, LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hslot : ∀ m : Fin M, slotOp m (fermE (k := k) i i) v₀ S =
        if i ∈ S m then v₀ S else 0 := by
      intro m
      change (if i ∈ S m then (fermSign (S m) i : k) *
          (if i ∉ (S m).erase i then (fermSign ((S m).erase i) i : k) *
            v₀ (Function.update S m (insert i ((S m).erase i))) else 0) else 0) = _
      by_cases hi : i ∈ S m
      · have hi' : i ∉ (S m).erase i := Finset.notMem_erase i (S m)
        have hferm : fermSign ((S m).erase i) i = fermSign (S m) i := by
          unfold fermSign; congr 2; ext t
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, ht⟩, hlt⟩ => ⟨ht, hlt⟩, fun ⟨ht, hlt⟩ => ⟨⟨ne_of_lt hlt, ht⟩, hlt⟩⟩
        rw [if_pos hi, if_pos hi', if_pos hi, Finset.insert_erase hi, Function.update_eq_self,
          hferm, ← mul_assoc]
        have hsq : (fermSign (S m) i : k) * (fermSign (S m) i : k) = 1 := by
          rw [← Int.cast_mul, fermSign_mul_self, Int.cast_one]
        rw [hsq, one_mul]
      · simp [hi]
    simp_rw [hslot]
    by_cases hS : S = S₀
    · subst hS
      simp only [v₀, ↓reduceIte, mul_one, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.sum_boole, hcount i]
    · simp [v₀, hS]
  have hcartan : ∀ f : MvPolynomial (Fin n) k,
      tensorRep n M k (cartanEmbed n k f) v₀ =
        (MvPolynomial.eval (fun i => (lam i : k)) f) • v₀ := by
    intro f
    rw [← cartanAlgHom_eq_cartanEmbed]
    induction f using MvPolynomial.induction_on with
    | C c =>
      have h1 : cartanAlgHom n k (MvPolynomial.C c) = algebraMap k (Ugl n k) c :=
        (cartanAlgHom n k).commutes c
      rw [h1, AlgHom.commutes, MvPolynomial.eval_C]
      rfl
    | add p₁ p₂ hp₁ hp₂ =>
      have hadd1 := map_add (cartanAlgHom n k) p₁ p₂
      have hadd2 := map_add (tensorRep n M k) (cartanAlgHom n k p₁) (cartanAlgHom n k p₂)
      rw [hadd1, hadd2, LinearMap.add_apply, hp₁, hp₂, map_add, add_smul]
    | mul_X p₁ i hp₁ =>
      have hX : cartanAlgHom n k (MvPolynomial.X i) = glE n k i i :=
        evalComm_X (fun j : Fin n => glE n k j j) glE_diag_comm i
      rw [map_mul, map_mul, hX, Module.End.mul_apply, hdiag i, map_smul, hp₁, smul_smul,
        map_mul, MvPolynomial.eval_X, mul_comm]
  have h0 := hkern _ hp
  rw [hcartan p] at h0
  simpa [v₀] using h0

private lemma mvPoly_eq_zero_of_eval_antitone {n : ℕ} {k : Type*} [CommRing k] [IsDomain k] [CharZero k]
    (p : MvPolynomial (Fin n) k)
    (h : ∀ lam : Fin n → ℕ, (∀ i j : Fin n, i ≤ j → lam j ≤ lam i) →
      MvPolynomial.eval (fun i => (lam i : k)) p = 0) :
    p = 0 := by
  induction n with
  | zero =>
    have h0 : MvPolynomial.eval (fun i : Fin 0 => ((Fin.elim0 i : ℕ) : k)) p = 0 :=
      h Fin.elim0 (fun i => Fin.elim0 i)
    have hp : p = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => ((Fin.elim0 i : ℕ) : k)) p) := by
      have h1 : MvPolynomial.C ((MvPolynomial.isEmptyAlgEquiv k (Fin 0)) p) = p :=
        (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm_apply_apply p
      conv_lhs => rw [← h1]
      congr 1
      conv_rhs => rw [← h1]
      rw [MvPolynomial.eval_C]
    rw [hp, h0, map_zero]
  | succ n ih =>
    apply (MvPolynomial.finSuccEquiv k n).injective
    rw [map_zero]
    apply Polynomial.ext
    intro d
    rw [Polynomial.coeff_zero]
    apply ih
    intro mu hmu
    let M0 : ℕ := if hn : 0 < n then mu ⟨0, hn⟩ else 0
    let Q : Polynomial k := ((MvPolynomial.finSuccEquiv k n) p).map
      (MvPolynomial.eval fun i : Fin n => (mu i : k))
    have hQ_zero : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinj : Function.Injective (fun t : ℕ => ((M0 + t : ℕ) : k)) := fun a b hab => by
        have := Nat.cast_injective hab
        omega
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨t, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
      let lam : Fin (n + 1) → ℕ := Fin.cons (M0 + t) mu
      have hlam : ∀ i j : Fin (n + 1), i ≤ j → lam j ≤ lam i := by
        intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact le_rfl
          | succ j' =>
            simp only [lam, Fin.cons_zero, Fin.cons_succ, M0]
            have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j')
            rw [dif_pos hn]
            have := hmu ⟨0, hn⟩ j' (Fin.le_def.mpr (Nat.zero_le _))
            omega
        | succ i' =>
          induction j using Fin.cases with
          | zero =>
            exfalso
            exact absurd hij (Fin.not_le.mpr (Fin.succ_pos i'))
          | succ j' =>
            exact hmu i' j' (Fin.succ_le_succ_iff.mp hij)
      have heval : Polynomial.eval ((M0 + t : ℕ) : k) Q =
          MvPolynomial.eval (fun i => (lam i : k)) p := by
        dsimp only [Q]
        rw [← MvPolynomial.eval_eq_eval_mv_eval']
        congr 2
        funext i
        induction i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [heval]
      exact h lam hlam
    have hcoeff := congrArg (fun f : Polynomial k => f.coeff d) hQ_zero
    simpa [Q, Polynomial.coeff_map] using hcoeff

private lemma cartanEmbed_injective_mod_hcKernel (n : ℕ) (k : Type*) [CommRing k] [IsDomain k] [CharZero k]
    (p₁ p₂ : MvPolynomial (Fin n) k)
    (h : cartanEmbed n k p₁ - cartanEmbed n k p₂ ∈ hcKernel n k) : p₁ = p₂ := by
  have hsub : cartanEmbed n k (p₁ - p₂) ∈ hcKernel n k := by
    rw [← cartanAlgHom_eq_cartanEmbed, map_sub, cartanAlgHom_eq_cartanEmbed,
      cartanAlgHom_eq_cartanEmbed]
    exact h
  have h0 : p₁ - p₂ = 0 :=
    mvPoly_eq_zero_of_eval_antitone (p₁ - p₂)
      (eval_eq_zero_of_cartan_mem_hcKernel (p₁ - p₂) hsub)
  exact sub_eq_zero.mp h0

end UniquenessFermionRep

section ExplicitN2

private lemma explicit_n2 (k : Type*) [CommRing k] :
    let p2 : MvPolynomial (Fin 2) k :=
      (MvPolynomial.X 0 + MvPolynomial.C 1) * MvPolynomial.X 1
    ∃ (hp2 : (rhoShift 2 k p2).IsSymmetric),
      harishChandraInv 2 k p2 hp2 =
        (glE 2 k 0 0 + 1) * glE 2 k 1 1 - glE 2 k 1 0 * glE 2 k 0 1 := by
  intro p2
  have hshift : rhoShift 2 k p2 = MvPolynomial.esymm (Fin 2) k 2 := by
    have hes : MvPolynomial.esymm (Fin 2) k 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
      rw [MvPolynomial.esymm]
      have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
        have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := rfl
        rw [← hcard]
        exact Finset.powersetCard_self Finset.univ
      rw [hpc, Finset.sum_singleton, Fin.prod_univ_two]
    rw [hes]
    dsimp only [p2, rhoShift]
    simp only [map_mul, map_add, MvPolynomial.aeval_X]
    norm_num
  have hp2 : (rhoShift 2 k p2).IsSymmetric := by
    rw [hshift]
    exact MvPolynomial.esymm_isSymmetric (Fin 2) k 2
  refine ⟨hp2, ?_⟩
  have hq : (MvPolynomial.esymmAlgEquiv (Fin 2) k (Fintype.card_fin 2)).symm ⟨rhoShift 2 k p2, hp2⟩ =
      MvPolynomial.X (1 : Fin 2) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    dsimp only
    rw [hshift, MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom, MvPolynomial.aeval_X]
    rfl
  have hinv : harishChandraInv 2 k p2 hp2 =
      ∑ d ∈ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k).support,
        algebraMap k (Ugl 2 k) ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k).coeff d) *
          ((List.finRange 2).map fun r => capelliCoeff 2 k (r.1 + 1) ^ d r).prod := by
    unfold harishChandraInv
    generalize (MvPolynomial.esymmAlgEquiv (Fin 2) k (Fintype.card_fin 2)).symm ⟨rhoShift 2 k p2, hp2⟩ = q₀ at hq ⊢
    subst hq
    rfl
  rw [hinv]
  have hcap : (∑ d ∈ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k).support,
      algebraMap k (Ugl 2 k) ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k).coeff d) *
        ((List.finRange 2).map fun r => capelliCoeff 2 k (r.1 + 1) ^ d r).prod) =
      capelliCoeff 2 k 2 := by
    have hcomm_cap : ∀ i j : Fin 2,
        Commute (capelliCoeff 2 k (i.1 + 1)) (capelliCoeff 2 k (j.1 + 1)) := fun i j =>
      (Subalgebra.mem_center_iff.mp (capelliCoeff_mem_center 2 k (i.1 + 1)) _).symm
    exact evalComm_X (fun r : Fin 2 => capelliCoeff 2 k (r.1 + 1)) hcomm_cap 1
  rw [hcap]
  unfold capelliCoeff capelliDet
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · by_contra h1
        have h1' : σ 1 = 0 := Fin.ext (by have := (σ 1).2; change (σ 1).1 ≠ 1 at h1; omega)
        exact absurd (σ.injective (h1'.trans h0.symm)) (by decide)
    · right
      have h0' : σ 0 = 1 := Fin.ext (by have := (σ 0).2; have h0v : (σ 0).1 ≠ 0 := fun h => h0 (Fin.ext h); omega)
      ext i
      fin_cases i
      · exact congrArg Fin.val h0'
      · by_contra h1
        have h1' : σ 1 = 1 := Fin.ext (by have := (σ 1).2; change (σ 1).1 ≠ 0 at h1; omega)
        exact absurd (σ.injective (h1'.trans h0'.symm)) (by decide)
  have hfr : List.finRange 2 = [0, 1] := rfl
  rw [hperm, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1), hfr]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01' : (0 : Fin 2) ≠ 1 := by decide
  have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := Equiv.Perm.sign_swap h01'
  rw [Nat.sub_self, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_smul,
    map_one, hsgn, Units.val_one, Units.val_neg, Units.val_one, one_smul, neg_one_smul]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.coe_one, id_eq, ↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right,
    h10, h01', Fin.val_zero, Fin.val_one, Polynomial.mul_coeff_zero, Polynomial.coeff_add,
    Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  norm_num
  rw [sub_eq_add_neg, add_comm (1 : Ugl 2 k)]

end ExplicitN2

theorem OMA.solution : type_of% @OMA.S_mo_434332.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact capelliCoeff_mem_center
  · exact harishChandraInv_spec
  · exact cartanEmbed_injective_mod_hcKernel
  · exact explicit_n2
