import OMAStatements.S_mo_498549
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace OMA.S_mo_498549

open Set

private abbrev Bounded (d k B : ℕ) := {P : IntegralPolytope (d+1) k // inBox B P}

private theorem convex_of (d k : ℕ) (P : IntegralPolytope (d+1) k) : Convex ℝ P.val := by
  obtain ⟨S, hS⟩ := P.property.1
  rw [hS]
  exact convex_convexHull ℝ _

private def line {d B : ℕ} (u : GridPoint d B) : ℝ →ᵃ[ℝ] RealPoint (d+1) :=
  AffineMap.pi fun i => Fin.cases (AffineMap.id ℝ ℝ)
    (fun j => AffineMap.const ℝ ℝ ((u j).val : ℝ)) i

private theorem line_eq {d B : ℕ} (u : GridPoint d B) (t : Fin B) :
    line u t.val = gridPoint (Fin.cons t u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [line, gridPoint]

private theorem between {d k B : ℕ} (P : IntegralPolytope (d+1) k) (u : GridPoint d B)
    {a t b : Fin B} (ha : gridPoint (Fin.cons a u) ∈ P.val)
    (hb : gridPoint (Fin.cons b u) ∈ P.val) (hat : a ≤ t) (htb : t ≤ b) :
    gridPoint (Fin.cons t u) ∈ P.val := by
  let I := (line u) ⁻¹' P.val
  have hI : Convex ℝ I := (convex_of d k P).affine_preimage (line u)
  have ha' : (a.val : ℝ) ∈ I := by
    change line u a.val ∈ P.val
    rwa [line_eq]
  have hb' : (b.val : ℝ) ∈ I := by
    change line u b.val ∈ P.val
    rwa [line_eq]
  have ht : (t.val : ℝ) ∈ I := hI.ordConnected.out ha' hb' ⟨by exact_mod_cast hat, by exact_mod_cast htb⟩
  change line u t.val ∈ P.val at ht
  rwa [line_eq] at ht

private noncomputable def sectionPoints {d k B : ℕ} (P : IntegralPolytope (d+1) k)
    (u : GridPoint d B) : Finset (Fin B) := by
  classical
  exact Finset.univ.filter fun t => gridPoint (Fin.cons t u) ∈ P.val

private theorem mem_points {d k B : ℕ} (P : IntegralPolytope (d+1) k)
    (u : GridPoint d B) (t : Fin B) :
    t ∈ sectionPoints P u ↔ gridPoint (Fin.cons t u) ∈ P.val := by
  classical
  simp [sectionPoints]

private noncomputable def endpoints {d k B : ℕ} (P : IntegralPolytope (d+1) k)
    (u : GridPoint d B) : Option (Fin B × Fin B) :=
  if h : (sectionPoints P u).Nonempty then
    some ((sectionPoints P u).min' h, (sectionPoints P u).max' h)
  else none

private theorem endpoints_spec {d k B : ℕ} (P : IntegralPolytope (d+1) k)
    (u : GridPoint d B) (t : Fin B) :
    gridPoint (Fin.cons t u) ∈ P.val ↔
      ∃ ab : Fin B × Fin B, endpoints P u = some ab ∧ ab.1 ≤ t ∧ t ≤ ab.2 := by
  let T := sectionPoints P u
  by_cases h : T.Nonempty
  · rw [show endpoints P u = some (T.min' h, T.max' h) by simp [endpoints, T, h]]
    have hmin := (mem_points P u _).mp (T.min'_mem h)
    have hmax := (mem_points P u _).mp (T.max'_mem h)
    constructor
    · intro ht
      have ht' : t ∈ T := (mem_points P u t).mpr ht
      exact ⟨_, rfl, T.min'_le t ht', T.le_max' t ht'⟩
    · rintro ⟨⟨a,b⟩, hab, ha, hb⟩
      injection hab with hab
      cases hab
      exact between P u hmin hmax ha hb
  · have hn : endpoints P u = none := by simp [endpoints, T, h]
    rw [hn]
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    exact fun ht => h ⟨t, (mem_points P u t).mpr ht⟩

private theorem code_injective (d k B : ℕ) :
    Function.Injective (fun P : Bounded d k B => endpoints (B := B) P.val) := by
  intro P Q hpq
  have hgrid (x : GridPoint (d+1) B) :
      gridPoint x ∈ P.val.val ↔ gridPoint x ∈ Q.val.val := by
    rw [← Fin.cons_self_tail x, endpoints_spec, endpoints_spec]
    have he := congrFun hpq (Fin.tail x)
    change endpoints P.val (Fin.tail x) = endpoints Q.val (Fin.tail x) at he
    rw [he]
  apply Subtype.ext
  apply Subtype.ext
  obtain ⟨S, hS⟩ := P.property
  obtain ⟨T, hT⟩ := Q.property
  apply Subset.antisymm
  · rw [hS]
    apply convexHull_min _ (convex_of d k Q.val)
    rintro _ ⟨x,hx,rfl⟩
    apply (hgrid x).mp
    rw [hS]
    exact subset_convexHull ℝ _ ⟨x,hx,rfl⟩
  · rw [hT]
    apply convexHull_min _ (convex_of d k P.val)
    rintro _ ⟨x,hx,rfl⟩
    apply (hgrid x).mpr
    rw [hT]
    exact subset_convexHull ℝ _ ⟨x,hx,rfl⟩

private theorem count_bound (d k B : ℕ) (hn : normalized (d+1) k B) :
    Finite (Classes (d+1) k) ∧ Nat.card (Classes (d+1) k) ≤ (1+B^2) ^ (B^d) := by
  classical
  let code : Bounded d k B → (GridPoint d B → Option (Fin B × Fin B)) :=
    fun P => endpoints P.val
  have hi : Function.Injective code := code_injective d k B
  let : Finite (Bounded d k B) := Finite.of_injective code hi
  let f : Bounded d k B → Classes (d+1) k := fun P => Quot.mk _ P.val
  have hs : Function.Surjective f := by
    intro q
    induction q using Quot.inductionOn with
    | _ P =>
      obtain ⟨Q,hq,heq⟩ := hn P
      exact ⟨⟨Q,hq⟩, (Quot.sound heq).symm⟩
  refine ⟨Finite.of_surjective f hs, (Nat.card_le_card_of_surjective _ hs).trans ?_⟩
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, sq, Nat.add_comm] using
    (Nat.card_le_card_of_injective code hi)

private theorem strict_base (B : ℕ) (hB : 5 ≤ B) : 1 + B^2 < 2 ^ B := by
  induction B, hB using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    have hs : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have hbound : 1 + (n + 1) ^ 2 ≤ (1+n^2)*2 := by nlinarith
    exact hbound.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))

end OMA.S_mo_498549

open OMA.S_mo_498549

theorem OMA.solution : type_of% @OMA.S_mo_498549.main := by
  refine ⟨count_bound, fun d k h => (count_bound _ _ _ h).2, ?_⟩
  intro d B hB
  rw [pow_succ B d, Nat.mul_comm (B ^ d) B, pow_mul]
  exact pow_lt_pow_left₀ (strict_base B hB) (by omega) (by positivity)
