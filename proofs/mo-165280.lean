import OMAStatements.S_mo_165280

/-!
Witness: the lamplighter group `L = ⟨a, t | a², [a, tᵏ a t⁻ᵏ] (k ≥ 1)⟩`.

* `L` is not finitely presented (Baumslag). If it were, the kernel of the presentation map
  from the free group on `a, t` would be the normal closure of a finite set (Tietze, proved
  below as `ker_fng`), hence the normal closure of finitely many of the defining relators.
  But the permutations `a ↦ swap 0 (m+1)`, `t ↦ (x ↦ x + 1)` of `ℤ` satisfy the first
  `m` commutator relators and not the next one.
* Inside `L`, the conjugates `a_i = tⁱ a t⁻ⁱ` pairwise commute and are involutions; every
  conjugate of `a` is some `a_i`, so the normal closure `B` of `a` is abelian of exponent 2;
  `L / B` is cyclic, so `[L, L] ≤ B`.
-/

open Subgroup
open scoped commutatorElement

namespace OMA.P_mo_165280

/-! Finite presentability does not depend on the chosen finite generating set -/

theorem ker_fng {H : Type*} [Group H] (hH : Group.IsFinitelyPresented H) {α : Type*} [Finite α]
    (π : FreeGroup α →* H) (hπ : Function.Surjective π) :
    π.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨n, φ, hφ, S, hS, hSφ⟩ := hH.out
  let α' : FreeGroup (Fin n) →* FreeGroup α :=
    FreeGroup.lift (fun i => Function.surjInv hπ (φ (FreeGroup.of i)))
  let β : FreeGroup α →* FreeGroup (Fin n) :=
    FreeGroup.lift (fun x => Function.surjInv hφ (π (FreeGroup.of x)))
  have hα : ∀ w, π (α' w) = φ w := by
    intro w
    have : π.comp α' = φ := by
      apply FreeGroup.ext_hom
      intro i
      simp [α', Function.surjInv_eq hπ]
    exact DFunLike.congr_fun this w
  have hβ : ∀ w, φ (β w) = π w := by
    intro w
    have : φ.comp β = π := by
      apply FreeGroup.ext_hom
      intro x
      simp [β, Function.surjInv_eq hφ]
    exact DFunLike.congr_fun this w
  refine ⟨α' '' S ∪ Set.range (fun x : α => (FreeGroup.of x)⁻¹ * α' (β (FreeGroup.of x))),
    (hS.image _).union (Set.finite_range _), ?_⟩
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro y (⟨s, hs, rfl⟩ | ⟨x, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, hα]
      have : s ∈ φ.ker := hSφ ▸ subset_normalClosure hs
      exact MonoidHom.mem_ker.mp this
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hα, hβ, inv_mul_cancel]
  · intro w hw
    set N := normalClosure
      (α' '' S ∪ Set.range (fun x : α => (FreeGroup.of x)⁻¹ * α' (β (FreeGroup.of x))))
    have hcomp : (QuotientGroup.mk' N).comp (α'.comp β) = QuotientGroup.mk' N := by
      apply FreeGroup.ext_hom
      intro x
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      rw [eq_comm, QuotientGroup.eq]
      exact subset_normalClosure (Or.inr ⟨x, rfl⟩)
    have h1 : β w ∈ normalClosure S := by
      rw [hSφ, MonoidHom.mem_ker, hβ]
      exact MonoidHom.mem_ker.mp hw
    have h2 : α' (β w) ∈ N := by
      have : normalClosure S ≤ N.comap α' := by
        apply normalClosure_le_normal
        intro s hs
        exact subset_normalClosure (Or.inl ⟨s, hs, rfl⟩)
      exact Subgroup.mem_comap.mp (this h1)
    have h3 : (QuotientGroup.mk' N) w = 1 := by
      rw [← hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact h2
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h3

/-! The presentation -/

abbrev F := FreeGroup (Fin 2)

def a : F := FreeGroup.of 0

def t : F := FreeGroup.of 1

/-- The relator `[a, t^(k+1) a t^-(k+1)]`. -/
def rel (k : ℕ) : F := ⁅a, t ^ (k + 1) * a * (t ^ (k + 1))⁻¹⁆

def R : Set F := insert (a ^ 2) (Set.range rel)

def Rm (m : ℕ) : Set F := insert (a ^ 2) (rel '' Set.Iio m)

lemma Rm_mono {m m' : ℕ} (h : m ≤ m') : Rm m ⊆ Rm m' := by
  intro x hx
  simp only [Rm, Set.mem_insert_iff, Set.mem_image, Set.mem_Iio] at hx ⊢
  rcases hx with hx | ⟨k, hk, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨k, lt_of_lt_of_le hk h, hx⟩

def U : Subgroup F where
  carrier := {x | ∃ m, x ∈ normalClosure (Rm m)}
  one_mem' := ⟨0, one_mem _⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨max m m', mul_mem (normalClosure_mono (Rm_mono (le_max_left m m')) hm)
      (normalClosure_mono (Rm_mono (le_max_right m m')) hm')⟩
  inv_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, inv_mem hm⟩

lemma mem_U {x : F} : x ∈ U ↔ ∃ m, x ∈ normalClosure (Rm m) := Iff.rfl

lemma U_normal : U.Normal := by
  constructor
  intro x hx g
  obtain ⟨m, hm⟩ := mem_U.mp hx
  exact mem_U.mpr ⟨m, (normalClosure_normal (s := Rm m)).conj_mem x hm g⟩

lemma ncl_R_le : normalClosure R ≤ U := by
  have := U_normal
  apply normalClosure_le_normal
  intro x hx
  simp only [R, Set.mem_insert_iff, Set.mem_range] at hx
  rcases hx with rfl | ⟨k, rfl⟩
  · exact mem_U.mpr ⟨0, subset_normalClosure (Set.mem_insert _ _)⟩
  · refine mem_U.mpr ⟨k + 1, subset_normalClosure (Set.mem_insert_of_mem _ ⟨k, ?_, rfl⟩)⟩
    exact Set.mem_Iio.mpr (Nat.lt_succ_self k)

/-! The permutation witnesses -/

def ψ (m : ℕ) : F →* Equiv.Perm ℤ :=
  FreeGroup.lift ![Equiv.swap 0 ((m : ℤ) + 1), Equiv.addRight 1]

lemma ψ_a (m : ℕ) : ψ m a = Equiv.swap 0 ((m : ℤ) + 1) := by
  simp [ψ, a]

lemma ψ_t (m : ℕ) : ψ m t = Equiv.addRight 1 := by
  simp [ψ, t]

lemma addRight_pow (n : ℕ) (x : ℤ) : ((Equiv.addRight (1 : ℤ)) ^ n) x = x + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.coe_addRight]
    push_cast
    ring

lemma ψ_conj (m k : ℕ) : ψ m (t ^ (k + 1) * a * (t ^ (k + 1))⁻¹) =
    Equiv.swap ((k : ℤ) + 1) ((m : ℤ) + 1 + ((k : ℤ) + 1)) := by
  rw [map_mul, map_mul, map_inv, map_pow, ψ_a, ψ_t, ← Equiv.swap_apply_apply, addRight_pow,
    addRight_pow]
  simp only [Nat.cast_add, Nat.cast_one, zero_add]

lemma swap_comm_of_disjoint {p q r s : ℤ} (h1 : p ≠ r) (h2 : p ≠ s) (h3 : q ≠ r)
    (h4 : q ≠ s) : Equiv.swap p q * Equiv.swap r s = Equiv.swap r s * Equiv.swap p q := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma not_comm (m : ℕ) :
    Equiv.swap (0 : ℤ) ((m : ℤ) + 1) * Equiv.swap ((m : ℤ) + 1) ((m : ℤ) + 1 + ((m : ℤ) + 1)) ≠
      Equiv.swap ((m : ℤ) + 1) ((m : ℤ) + 1 + ((m : ℤ) + 1)) * Equiv.swap (0 : ℤ) ((m : ℤ) + 1) := by
  intro h
  have := congrArg (fun f : Equiv.Perm ℤ => f 0) h
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at this
  split_ifs at this <;> omega

lemma ψ_kills (m : ℕ) : normalClosure (Rm m) ≤ (ψ m).ker := by
  apply normalClosure_le_normal
  intro x hx
  simp only [Rm, Set.mem_insert_iff, Set.mem_image, Set.mem_Iio] at hx
  rcases hx with rfl | ⟨k, hk, rfl⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, ψ_a, pow_two, Equiv.swap_mul_self]
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, rel, map_commutatorElement, ψ_a, ψ_conj,
      commutatorElement_eq_one_iff_mul_comm]
    apply swap_comm_of_disjoint <;> omega

/-! The lamplighter group is not finitely presented -/

abbrev L := PresentedGroup R

lemma ker_mk : (PresentedGroup.mk R).ker = normalClosure R := by
  ext x
  rw [MonoidHom.mem_ker]
  exact PresentedGroup.mk_eq_one_iff

lemma not_fp : ¬ Group.IsFinitelyPresented L := by
  intro hL
  obtain ⟨S, hS, hSeq⟩ := ker_fng hL (PresentedGroup.mk R) (PresentedGroup.mk_surjective R)
  have hSm : ∀ s ∈ S, ∃ m, s ∈ normalClosure (Rm m) := by
    intro s hs
    have : s ∈ normalClosure R := by
      rw [← ker_mk, ← hSeq]
      exact subset_normalClosure hs
    exact mem_U.mp (ncl_R_le this)
  choose! f hf using hSm
  have hSM : S ⊆ normalClosure (Rm (hS.toFinset.sup f)) := by
    intro s hs
    exact normalClosure_mono (Rm_mono (Finset.le_sup (hS.mem_toFinset.mpr hs))) (hf s hs)
  set M := hS.toFinset.sup f
  have h1 : rel M ∈ normalClosure (Rm M) := by
    have : rel M ∈ normalClosure R := subset_normalClosure (Set.mem_insert_of_mem _ ⟨M, rfl⟩)
    rw [← ker_mk, ← hSeq] at this
    exact normalClosure_le_normal hSM this
  have h2 := ψ_kills M h1
  rw [MonoidHom.mem_ker, rel, map_commutatorElement, ψ_a, ψ_conj,
    commutatorElement_eq_one_iff_mul_comm] at h2
  exact not_comm M h2

lemma fg : Group.FG L := by
  rw [Group.fg_iff]
  exact ⟨Set.range PresentedGroup.of, PresentedGroup.closure_range_of R, Set.finite_range _⟩

/-! Structure of the lamplighter group -/

def A : L := PresentedGroup.of 0

def T : L := PresentedGroup.of 1

lemma mk_a : PresentedGroup.mk R a = A := rfl

lemma mk_t : PresentedGroup.mk R t = T := rfl

lemma A_sq : A * A = 1 := by
  have h : PresentedGroup.mk R (a ^ 2) = 1 := PresentedGroup.one_of_mem (Set.mem_insert _ _)
  rw [map_pow, mk_a, pow_two] at h
  exact h

lemma A_comm_nat (k : ℕ) :
    A * (T ^ (k + 1) * A * (T ^ (k + 1))⁻¹) = (T ^ (k + 1) * A * (T ^ (k + 1))⁻¹) * A := by
  have h : PresentedGroup.mk R (rel k) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  rw [rel, map_commutatorElement, map_mul, map_mul, map_inv, map_pow, mk_a, mk_t,
    commutatorElement_eq_one_iff_mul_comm] at h
  exact h

def ak (i : ℤ) : L := T ^ i * A * T ^ (-i)

lemma conj_ak (i j : ℤ) : T ^ i * ak j * T ^ (-i) = ak (i + j) := by
  simp only [ak]
  group

lemma ak_zero : ak 0 = A := by
  simp [ak]

lemma ak_comm_pos (k : ℕ) : A * ak ((k : ℤ) + 1) = ak ((k : ℤ) + 1) * A := by
  have e : ak ((k : ℤ) + 1) = T ^ (k + 1) * A * (T ^ (k + 1))⁻¹ := by
    simp only [ak]
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [e]
  exact A_comm_nat k

lemma ak_comm (i j : ℤ) : ak i * ak j = ak j * ak i := by
  have key : ∀ i j : ℤ, i < j → ak i * ak j = ak j * ak i := by
    intro i j hij
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - i - 1 by omega)
    have hj : ak j = T ^ i * ak ((k : ℤ) + 1) * T ^ (-i) := by
      rw [conj_ak]
      congr 1
      omega
    have hi : ak i = T ^ i * A * T ^ (-i) := rfl
    rw [hi, hj]
    have h := ak_comm_pos k
    calc T ^ i * A * T ^ (-i) * (T ^ i * ak ((k : ℤ) + 1) * T ^ (-i))
        = T ^ i * (A * ak ((k : ℤ) + 1)) * T ^ (-i) := by group
      _ = T ^ i * (ak ((k : ℤ) + 1) * A) * T ^ (-i) := by rw [h]
      _ = T ^ i * ak ((k : ℤ) + 1) * T ^ (-i) * (T ^ i * A * T ^ (-i)) := by group
  rcases lt_trichotomy i j with h | rfl | h
  · exact key i j h
  · rfl
  · exact (key j i h).symm

lemma ak_sq (i : ℤ) : ak i * ak i = 1 := by
  calc ak i * ak i = T ^ i * (A * A) * T ^ (-i) := by simp only [ak]; group
    _ = 1 := by rw [A_sq]; group

/-- Elements whose conjugation action permutes the `a_i`. -/
def H : Subgroup L where
  carrier := {g | ∀ i, (∃ j, g * ak i * g⁻¹ = ak j) ∧ ∃ j, g⁻¹ * ak i * g = ak j}
  one_mem' := by
    intro i
    exact ⟨⟨i, by group⟩, ⟨i, by group⟩⟩
  mul_mem' := by
    intro g h hg hh i
    simp only [Set.mem_ofPred_eq] at hg hh
    obtain ⟨j, hj⟩ := (hh i).1
    obtain ⟨l, hl⟩ := (hg j).1
    obtain ⟨j', hj'⟩ := (hg i).2
    obtain ⟨l', hl'⟩ := (hh j').2
    refine ⟨⟨l, ?_⟩, ⟨l', ?_⟩⟩
    · rw [← hl, ← hj]
      group
    · rw [← hl', ← hj']
      group
  inv_mem' := by
    intro g hg i
    simp only [Set.mem_ofPred_eq] at hg
    obtain ⟨j, hj⟩ := (hg i).2
    obtain ⟨j', hj'⟩ := (hg i).1
    refine ⟨⟨j, ?_⟩, ⟨j', ?_⟩⟩
    · rw [← hj]
      group
    · rw [← hj']
      group

lemma A_mem_H : A ∈ H := by
  intro i
  have h := ak_comm 0 i
  rw [ak_zero] at h
  refine ⟨⟨i, ?_⟩, ⟨i, ?_⟩⟩
  · rw [h]
    group
  · calc A⁻¹ * ak i * A = A⁻¹ * (A * ak i) := by rw [h]; group
      _ = ak i := by group

lemma T_mem_H : T ∈ H := by
  intro i
  refine ⟨⟨1 + i, ?_⟩, ⟨-1 + i, ?_⟩⟩
  · rw [← conj_ak]
    group
  · rw [← conj_ak]
    group

lemma conj_mem (g : L) (i : ℤ) : ∃ j, g * ak i * g⁻¹ = ak j := by
  have hg : g ∈ H := by
    apply PresentedGroup.generated_by
    intro x
    fin_cases x
    · exact A_mem_H
    · exact T_mem_H
  exact (hg i).1

lemma C_comm : ∀ x ∈ closure (Set.range ak), ∀ y ∈ closure (Set.range ak), x * y = y * x := by
  have h1 : closure (Set.range ak) ≤ centralizer (Set.range ak) := by
    rw [closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact ak_comm j i
  have h2 : closure (Set.range ak) ≤ centralizer (closure (Set.range ak) : Set L) := by
    rw [closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_centralizer_iff]
    intro y hy
    exact ((mem_centralizer_iff.mp (h1 hy)) (ak i) ⟨i, rfl⟩).symm
  intro x hx y hy
  exact (mem_centralizer_iff.mp (h2 hy)) x hx

lemma C_sq : ∀ x ∈ closure (Set.range ak), x * x = 1 := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ak_sq i
  | one => simp
  | mul x y hx hy ihx ihy =>
    calc x * y * (x * y) = x * (y * x) * y := by group
      _ = x * (x * y) * y := by rw [C_comm y hy x hx]
      _ = (x * x) * (y * y) := by group
      _ = 1 := by rw [ihx, ihy, one_mul]
  | inv x hx ih =>
    rw [← mul_inv_rev, ih, inv_one]

lemma B_le_C : normalClosure ({A} : Set L) ≤ closure (Set.range ak) := by
  show closure (Group.conjugatesOfSet ({A} : Set L)) ≤ closure (Set.range ak)
  apply Subgroup.closure_mono
  intro x hx
  rw [Group.mem_conjugatesOfSet_iff] at hx
  obtain ⟨y, hy, hconj⟩ := hx
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rw [isConj_iff] at hconj
  obtain ⟨c, rfl⟩ := hconj
  obtain ⟨j, hj⟩ := conj_mem c 0
  rw [ak_zero] at hj
  exact ⟨j, hj.symm⟩

lemma comm_le_B : commutator L ≤ normalClosure ({A} : Set L) := by
  set B := normalClosure ({A} : Set L)
  have hq : ∀ g : L, (QuotientGroup.mk' B) g ∈ Subgroup.zpowers ((QuotientGroup.mk' B) T) := by
    intro g
    have : g ∈ (Subgroup.zpowers ((QuotientGroup.mk' B) T)).comap (QuotientGroup.mk' B) := by
      apply PresentedGroup.generated_by
      intro x
      fin_cases x
      · have hA : (QuotientGroup.mk' B) A = 1 := by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact subset_normalClosure rfl
        show A ∈ (Subgroup.zpowers ((QuotientGroup.mk' B) T)).comap (QuotientGroup.mk' B)
        rw [Subgroup.mem_comap, hA]
        exact one_mem _
      · exact mem_zpowers _
    exact this
  rw [_root_.commutator_def, commutator_le]
  intro g _ h _
  have hB : (QuotientGroup.mk' B) ⁅g, h⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hq g)
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hq h)
    rw [← hm, ← hn, zpow_mul_comm]
  rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hB

end OMA.P_mo_165280

open OMA.P_mo_165280

theorem OMA.solution : type_of% @OMA.S_mo_165280.main := by
  refine ⟨L, inferInstance, fg, not_fp, ?_, ?_⟩
  · intro x hx y hy
    exact C_comm x (B_le_C (comm_le_B hx)) y (B_le_C (comm_le_B hy))
  · intro n hn g hg
    refine ⟨2, by norm_num, ?_⟩
    have h1 : g ∈ commutator L := by
      rw [← top_lowerCentralSeries_one]
      exact (⊤ : Subgroup L).lowerCentralSeries_antitone hn hg
    have h2 := C_sq g (B_le_C (comm_le_B h1))
    rw [pow_two, h2]
    exact one_mem _
