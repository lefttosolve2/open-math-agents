import OMAStatements.S_mo_511095
import Mathlib

namespace OMA.MO511095Proof

open FirstOrder FirstOrder.Language

private inductive AddFunc : ℕ → Type
  | add : AddFunc 2

private abbrev addLang : FirstOrder.Language.{0, 0} where
  Functions := AddFunc
  Relations := fun _ => Empty

private instance ratStruct : addLang.Structure ℚ where
  funMap
    | .add, xs => xs 0 + xs 1
  RelMap r := nomatch r

private def Y : addLang.Substructure (ℕ → ℚ) where
  carrier := { y : ℕ → ℚ | ∃ N : ℕ, ∀ i ≥ N, ∃ k : ℤ, y i = (k : ℚ) }
  fun_mem := by
    intro m f xs hxs
    cases f with
    | add =>
      obtain ⟨N₀, hN₀⟩ := hxs 0
      obtain ⟨N₁, hN₁⟩ := hxs 1
      refine ⟨max N₀ N₁, fun i hi => ?_⟩
      obtain ⟨k₀, hk₀⟩ := hN₀ i (le_trans (le_max_left _ _) hi)
      obtain ⟨k₁, hk₁⟩ := hN₁ i (le_trans (le_max_right _ _) hi)
      refine ⟨k₀ + k₁, ?_⟩
      change xs 0 i + xs 1 i = ((k₀ + k₁ : ℤ) : ℚ)
      rw [hk₀, hk₁, Int.cast_add]

private lemma Y_surj :
    ∀ (F : Finset ℕ) (g : ℕ → ℚ), ∃ y ∈ Y, ∀ i ∈ F, y i = g i := by
  classical
  intro F g
  refine ⟨fun i => if i ∈ F then g i else 0, ?_, ?_⟩
  · refine ⟨F.sup id + 1, fun i hi => ?_⟩
    have hiF : i ∉ F := by
      intro hmem
      have hle : i ≤ F.sup id := Finset.le_sup (f := id) hmem
      omega
    exact ⟨0, by simp [hiF]⟩
  · intro i hi
    simp [hi]

private def addTerm : addLang.Term (Unit ⊕ Fin 1) :=
  Term.func (L := addLang) AddFunc.add
    ![Term.var (Sum.inr (0 : Fin 1)), Term.var (Sum.inr (0 : Fin 1))]

private def phi : addLang.Formula Unit :=
  BoundedFormula.ex (addTerm.bdEqual (Term.var (Sum.inl ())))

private lemma phi_realize_iff (y : Y) :
    phi.Realize (fun _ => y) ↔ ∃ z : Y, ∀ i : ℕ, z.1 i + z.1 i = y.1 i := by
  simp only [phi, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual]
  have hterm : ∀ (z : Y) (i : ℕ),
      (Term.realize (Sum.elim (fun _ : Unit => y) (Fin.snoc default z)) addTerm).1 i =
        z.1 i + z.1 i := by
    intro z i
    unfold addTerm
    rw [Term.realize_func]
    change (Term.realize (Sum.elim (fun _ : Unit => y) (Fin.snoc default z))
        (Term.var (L := addLang) (Sum.inr (0 : Fin 1)))).1 i +
      (Term.realize (Sum.elim (fun _ : Unit => y) (Fin.snoc default z))
        (Term.var (L := addLang) (Sum.inr (0 : Fin 1)))).1 i = z.1 i + z.1 i
    simp only [Term.realize_var, Sum.elim_inr]
    change (Fin.snoc (α := fun _ : Fin 1 => Y) default z (Fin.last 0)).1 i +
      (Fin.snoc (α := fun _ : Fin 1 => Y) default z (Fin.last 0)).1 i = z.1 i + z.1 i
    rw [Fin.snoc_last]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, fun i => ?_⟩
    have hval := congrArg (fun u : Y => u.1 i) hz
    rw [hterm, Term.realize_var] at hval
    exact hval
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    funext i
    rw [hterm, Term.realize_var]
    exact hz i

private def halfEquiv (n : ℕ) : (Fin n → ℚ) ≃[addLang] (Fin n → ℚ) where
  toFun v := fun j => (2 : ℚ)⁻¹ * v j
  invFun v := fun j => (2 : ℚ) * v j
  left_inv v := by
    funext j
    ring
  right_inv v := by
    funext j
    ring
  map_fun' := by
    intro m f xs
    cases f with
    | add =>
      funext j
      change (2 : ℚ)⁻¹ * (xs 0 j + xs 1 j) = (2 : ℚ)⁻¹ * xs 0 j + (2 : ℚ)⁻¹ * xs 1 j
      ring
  map_rel' := by
    intro m r
    exact nomatch r

end OMA.MO511095Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511095.main) := by
  intro hmain
  obtain ⟨φ', n, hφ'⟩ :=
    hmain OMA.MO511095Proof.addLang ℚ ℕ OMA.MO511095Proof.Y OMA.MO511095Proof.Y_surj
      OMA.MO511095Proof.phi
  let y1 : OMA.MO511095Proof.Y := ⟨fun _ => (1 : ℚ), ⟨0, fun _ _ => ⟨1, by norm_num⟩⟩⟩
  let y2 : OMA.MO511095Proof.Y := ⟨fun _ => (2 : ℚ), ⟨0, fun _ _ => ⟨2, by norm_num⟩⟩⟩
  have hy2 : OMA.MO511095Proof.phi.Realize (fun _ => y2) := by
    rw [OMA.MO511095Proof.phi_realize_iff]
    exact ⟨y1, fun _ => by norm_num [y1, y2]⟩
  have hy1 : ¬ OMA.MO511095Proof.phi.Realize (fun _ => y1) := by
    rw [OMA.MO511095Proof.phi_realize_iff]
    rintro ⟨z, hz⟩
    obtain ⟨N, hN⟩ := z.2
    obtain ⟨k, hk⟩ := hN N le_rfl
    have hEq : (k : ℚ) + (k : ℚ) = 1 := by
      have := hz N
      simpa [y1, hk] using this
    have hInt : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast
      linarith
    have h2k : 2 * k = 1 := Int.cast_inj.mp hInt
    omega
  obtain ⟨idx2, hidx2⟩ := hφ' y2
  have h2real : φ'.Realize (M := Fin n → ℚ) (fun _ => fun _ => (2 : ℚ)) := hidx2.mp hy2
  have hcomp :
      ((OMA.MO511095Proof.halfEquiv n : (Fin n → ℚ) → (Fin n → ℚ)) ∘
        fun _ : Unit => fun _ : Fin n => (2 : ℚ)) =
      (fun _ : Unit => fun _ : Fin n => (1 : ℚ)) := by
    funext _ j
    change (2 : ℚ)⁻¹ * (2 : ℚ) = 1
    norm_num
  have h1real : φ'.Realize (M := Fin n → ℚ) (fun _ => fun _ => (1 : ℚ)) := by
    rw [← hcomp]
    exact (FirstOrder.Language.StrongHomClass.realize_formula
      (OMA.MO511095Proof.halfEquiv n) φ').mpr h2real
  obtain ⟨idx1, hidx1⟩ := hφ' y1
  exact hy1 (hidx1.mpr h1real)
