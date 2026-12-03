import OMAStatements.S_mo_344459
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
open Set Function Metric
namespace IFS344459

def advance {X : Type*} (S : Set (X → X)) (A : Set X) : Set X := ⋃ f ∈ S, f '' A
def Attr {X : Type*} [TopologicalSpace X] (S : Set (X → X)) (A : Set X) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ advance S A = A
lemma mem_advance {X : Type*} {S : Set (X → X)} {A : Set X} {x : X} :
    x ∈ advance S A ↔ ∃ f ∈ S, ∃ y ∈ A, f y = x := by simp [advance]
lemma advance_mono {X : Type*} {S : Set (X → X)} {A B : Set X} (h : A ⊆ B) :
    advance S A ⊆ advance S B := by
  intro x hx
  rcases mem_advance.mp hx with ⟨f,hf,y,hy,rfl⟩
  exact mem_advance.mpr ⟨f,hf,y,h hy,rfl⟩
lemma maps {X : Type*} [TopologicalSpace X] {S : Set (X → X)} {A : Set X}
    (hA : Attr S A) {f : X → X} (hf : f ∈ S) : MapsTo f A A := by
  intro x hx
  rw [← hA.2.2]
  exact mem_advance.mpr ⟨f,hf,x,hx,rfl⟩
lemma invariant_subset {X : Type*} [MetricSpace X] {S : Set (X → X)} {A B : Set X}
    (hA : Attr S A) (hBne : B.Nonempty) (hBc : IsCompact B)
    (hmap : ∀ f ∈ S, MapsTo f B B)
    (hc : ∀ f ∈ S, ∃ k : NNReal, ContractingWith k f) : A ⊆ B := by
  obtain ⟨z,hz,hmax⟩ := hA.2.1.exists_isMaxOn hA.1 (continuous_infDist_pt B).continuousOn
  have hzrep : z ∈ advance S A := by rw [hA.2.2]; exact hz
  rcases mem_advance.mp hzrep with ⟨f,hf,x,hx,hfx⟩
  obtain ⟨k,hk⟩ := hc f hf
  obtain ⟨b,hb,hmin⟩ := hBc.exists_infDist_eq_dist hBne x
  have hdelta : infDist z B ≤ (k : ℝ) * infDist z B := by
    calc
      infDist z B = infDist (f x) B := by rw [hfx]
      _ ≤ dist (f x) (f b) := infDist_le_dist_of_mem (hmap f hf hb)
      _ ≤ (k : ℝ) * dist x b := hk.toLipschitzWith.dist_le_mul _ _
      _ = (k : ℝ) * infDist x B := by rw [← hmin]
      _ ≤ (k : ℝ) * infDist z B := mul_le_mul_of_nonneg_left (hmax hx) (by positivity)
  have hkR : (k : ℝ) < 1 := by exact_mod_cast hk.1
  have hz0 : infDist z B = 0 := by
    by_contra hn
    have hn0 : 0 ≤ infDist z B := infDist_nonneg
    have hp : 0 < infDist z B := by rcases hn0.eq_or_lt with h | h; exact (hn h.symm).elim; exact h
    have hh := mul_lt_mul_of_pos_right hkR hp
    linarith
  intro y hy
  apply (hBc.isClosed.mem_iff_infDist_zero hBne).mpr
  have hh : infDist y B ≤ infDist z B := hmax hy
  rw [hz0] at hh
  exact le_antisymm hh infDist_nonneg
lemma inclusion {X : Type*} [MetricSpace X] {S T : Set (X → X)} {A B : Set X}
    (hst : S ⊆ T) (hc : ∀ f ∈ S, ∃ k : NNReal, ContractingWith k f)
    (hA : Attr S A) (hB : Attr T B) : A ⊆ B :=
  invariant_subset hA hB.1 hB.2.1 (fun f hf => maps hB (hst hf)) hc

lemma whole : ∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S T : Set (X → X)) (A B C : Set X),
    S.Finite → T.Finite →
    (∀ f ∈ S ∪ T, ∃ k : NNReal, ContractingWith k f) →
    Attr S A → Attr T B → Attr (S ∪ T) C →
      C = closure (⋃ n : ℕ, (advance (S ∪ T))^[n] (A ∪ B)) ∧
      (∀ D : Set X, Attr (S ∩ T) D → D ⊆ A ∩ B) ∧
      (∀ D : Set X, Attr (S \ T) D → D ⊆ A) ∧
      (∀ D : Set X, Attr (T \ S) D → D ⊆ B) := by
  intro X _ _ S T A B C hSf hTf hc hA hB hC
  have hAC : A ⊆ C := inclusion subset_union_left (fun f hf => hc f (Or.inl hf)) hA hC
  have hBC : B ⊆ C := inclusion subset_union_right (fun f hf => hc f (Or.inr hf)) hB hC
  let V : Set X := ⋃ n : ℕ, (advance (S ∪ T))^[n] (A ∪ B)
  have hiter (n : ℕ) : (advance (S ∪ T))^[n] (A ∪ B) ⊆ C := by
    induction n with
    | zero => exact union_subset hAC hBC
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_mono ih).trans hC.2.2.le
  have hVC : V ⊆ C := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact hiter n hn
  have hUC : closure V ⊆ C := closure_minimal hVC hC.2.1.isClosed
  have hUc : IsCompact (closure V) := hC.2.1.of_isClosed_subset isClosed_closure hUC
  have hUne : (closure V).Nonempty := by
    obtain ⟨x,hx⟩ := hA.1
    refine ⟨x,subset_closure ?_⟩
    exact mem_iUnion.mpr ⟨0,by simpa using (show x ∈ A ∪ B from Or.inl hx)⟩
  have hm : ∀ f ∈ S ∪ T, MapsTo f (closure V) (closure V) := by
    intro f hf
    obtain ⟨k,hk⟩ := hc f hf
    have hcont := hk.toLipschitzWith.continuous
    have hVf : f '' V ⊆ V := by
      rintro y ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr ⟨n+1,?_⟩
      rw [Function.iterate_succ_apply']
      exact mem_advance.mpr ⟨f,hf,x,hn,rfl⟩
    have hclosure : f '' closure V ⊆ closure V :=
      (image_closure_subset_closure_image hcont).trans (closure_mono hVf)
    intro x hx
    exact hclosure ⟨x,hx,rfl⟩
  have hCU : C ⊆ closure V := invariant_subset hC hUne hUc hm hc
  refine ⟨Subset.antisymm hCU hUC,?_,?_,?_⟩
  · intro D hD
    exact subset_inter
      (inclusion inter_subset_left (fun f hf => hc f (Or.inl hf.1)) hD hA)
      (inclusion inter_subset_right (fun f hf => hc f (Or.inr hf.2)) hD hB)
  · intro D hD
    exact inclusion diff_subset (fun f hf => hc f (Or.inl hf.1)) hD hA
  · intro D hD
    exact inclusion diff_subset (fun f hf => hc f (Or.inr hf.1)) hD hB
end IFS344459

theorem OMA.solution : type_of% @OMA.S_mo_344459.main := by
  exact IFS344459.whole
