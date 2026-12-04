import OMAStatements.S_mo_398465
import Mathlib
open OMA.S_mo_398465

abbrev sphere398 (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1

lemma connected398 (n : ℕ) : ConnectedSpace (sphere398 n) := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  exact_mod_cast (show 1 < n + 2 by omega)

noncomputable def manifold398 (n : ℕ) : ManifoldData where
  carrier := sphere398 n
  topology := inferInstance
  dimension := n + 1
  compact := inferInstance
  connected := connected398 n
  hausdorff := inferInstance
  secondCountable := inferInstance
  charted := inferInstance

noncomputable def antipodal398 (n : ℕ) : (manifold398 n).carrier ≃ₜ (manifold398 n).carrier :=
  (Homeomorph.neg _).subtype fun x => by
    change dist x 0 = 1 ↔ dist (-x) 0 = 1
    simp

lemma antipodal_sq398 (n : ℕ) : antipodal398 n * antipodal398 n = 1 := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  change -(-x.val) = x.val
  simp

lemma antipodal_ne398 (n : ℕ) : antipodal398 n ≠ 1 := by
  let v : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have hv : v ∈ sphere398 n := by simp [v]
  intro h
  have he := DFunLike.congr_fun h (⟨v, hv⟩ : (manifold398 n).carrier)
  have he' : -v = v := congrArg Subtype.val he
  have hx := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 2)) => x 0) he'
  norm_num [v, EuclideanSpace.single, PiLp.single_apply] at hx

noncomputable def class398 (n : ℕ) : Classes := Quotient.mk manifoldSetoid (manifold398 n)

lemma class_injective398 : Function.Injective class398 := by
  intro n m h
  have hr : manifoldSetoid.r (manifold398 n) (manifold398 m) := Quotient.exact h
  have hd : n + 1 = m + 1 := hr.1
  omega

lemma class_symmetric398 (n : ℕ) : Symmetric (class398 n) := by
  let g := antipodal398 n
  have hgg : g * g = 1 := antipodal_sq398 n
  let G : Subgroup ((manifold398 n).carrier ≃ₜ (manifold398 n).carrier) :=
    { carrier := {x | x = 1 ∨ x = g}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        change a = 1 ∨ a = g at ha
        change b = 1 ∨ b = g at hb
        change a * b = 1 ∨ a * b = g
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hgg]
      inv_mem' := by
        intro a ha
        change a = 1 ∨ a = g at ha
        change a⁻¹ = 1 ∨ a⁻¹ = g
        rcases ha with rfl | rfl
        · simp
        · exact Or.inr (inv_eq_of_mul_eq_one_right hgg) }
  refine ⟨manifold398 n, rfl, G, ?_, g, Or.inr rfl, antipodal_ne398 n⟩
  apply ((Set.finite_singleton g).insert 1).subset
  intro x hx
  change x = 1 ∨ x = g at hx
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx

theorem OMA.solution : type_of% @OMA.S_mo_398465.main := by
  classical
  intro base N
  let k := N * base.card + 1
  let extra := (Finset.range k).image class398
  let sample := base ∪ extra
  have hbase : base ⊆ sample := Finset.subset_union_left
  have hextra : extra ⊆ sample := Finset.subset_union_right
  have hcard : extra.card = k := by
    simp [extra, Finset.card_image_of_injective _ class_injective398]
  have hfilter : sample.filter (fun c => ¬ Symmetric c) ⊆ base := by
    intro c hc
    obtain ⟨hcs, hcn⟩ := Finset.mem_filter.mp hc
    rcases Finset.mem_union.mp hcs with hb | he
    · exact hb
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact (hcn (class_symmetric398 i)).elim
  have hk : k ≤ sample.card := hcard ▸ Finset.card_le_card hextra
  refine ⟨sample, hbase, Finset.card_pos.mp (by dsimp [k] at hk; omega), ?_⟩
  calc
    _ ≤ N * base.card := Nat.mul_le_mul_left N (Finset.card_le_card hfilter)
    _ ≤ sample.card := by dsimp [k] at hk; omega
