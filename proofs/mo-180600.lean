import OMAStatements.S_mo_180600
import Mathlib

-- Problem: mo-180600
-- Upstream: https://mathoverflow.net/questions/180600
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_180600

open OMA.S_mo_180600
open scoped BigOperators

private def countBit (b : Bool) : ℤ := if b then 1 else 0

private lemma finSum_eq (n : ℕ) (g : Fin n → ℤ) :
    finSum n g = ∑ i, g i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

private lemma finCount_eq (n : ℕ) (p : Fin n → Bool) :
    (finCount n p : ℤ) = ∑ i, countBit (p i) := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    congr 1
    unfold countBit
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl]
    split <;> simp

private lemma pent_eq (M : PlanarCubicMap) (f : Fin M.F) :
    isPentagon M f = true ↔ M.sides f = 5 := by
  simp [isPentagon]

private lemma face_small (M : PlanarCubicMap) : ∃ f : Fin M.F, M.sides f ≤ 5 := by
  by_contra! h
  have he := M.euler
  rw [finSum_eq] at he
  have hz : (∑ f : Fin M.F, ((6 : ℤ) - M.sides f)) ≤ 0 :=
    Finset.sum_nonpos (fun f _ => by have := h f; omega)
  omega

private lemma euler_pentagons (M : PlanarCubicMap) (h : noSmallFaces M) :
    (∑ f, countBit (isPentagon M f)) =
      12 + ∑ f : Fin M.F, (M.sides f - 6 : ℕ) := by
  have he := M.euler
  rw [finSum_eq] at he
  have hpoint (f : Fin M.F) :
      countBit (isPentagon M f) = (6 : ℤ) - M.sides f + (M.sides f - 6 : ℕ) := by
    have hf := h f
    by_cases hp : M.sides f = 5
    · simp [countBit, isPentagon, hp]
    · have hnot : isPentagon M f = false := Bool.eq_false_iff.mpr (mt (pent_eq M f).mp hp)
      rw [hnot]
      simp only [countBit, Bool.false_eq_true, if_false]
      omega
  push_cast
  simp_rw [hpoint, Finset.sum_add_distrib, he]

private lemma independent_neighbors (M : PlanarCubicMap)
    (h : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5)
    (f : Fin M.F) (hf : 2 ≤ M.sides f) : 2 * pentNeighbors M f ≤ M.sides f := by
  let w (k : Fin (M.sides f)) := countBit (isPentagon M (M.nbr f k))
  let r := finRotate (M.sides f)
  have hc (k : Fin (M.sides f)) : w k + w (r k) ≤ 1 := by
    have : NeZero (M.sides f) := ⟨by omega⟩
    have hstep : r k = ⟨(k.val + 1) % M.sides f, Nat.mod_lt _ (M.sides_pos f)⟩ := by
      change finRotate (M.sides f) k = _
      rw [finRotate_apply]
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < M.sides f by omega)]
    have ha : M.adj (M.nbr f k) (M.nbr f (r k)) = true := by
      rw [hstep]
      exact M.trivalent_cycle f k
    by_cases hp : isPentagon M (M.nbr f k) = true
    · have hn := h _ _ ha ((pent_eq M _).mp hp)
      have hn' := Bool.eq_false_iff.mpr (mt (pent_eq M (M.nbr f (r k))).mp hn)
      simp [w, countBit, hp, hn']
    · have hp' := Bool.eq_false_iff.mpr hp
      dsimp [w]
      rw [hp']
      simp only [countBit, Bool.false_eq_true, if_false, zero_add]
      split <;> omega
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hc k)
  rw [Finset.sum_add_distrib, Equiv.sum_comp r w] at htotal
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htotal
  have hcount : (pentNeighbors M f : ℤ) = ∑ k, w k := finCount_eq _ _
  omega

private lemma neighbor_sum (M : PlanarCubicMap) (f : Fin M.F) (w : Fin M.F → ℤ) :
    (∑ k : Fin (M.sides f), w (M.nbr f k)) =
      ∑ v : Fin M.F, if M.adj f v then w v else 0 := by
  classical
  have hfilter :
      Finset.univ.image (M.nbr f) = Finset.univ.filter (fun v => M.adj f v = true) := by
    ext v
    simp [M.adj_iff]
  rw [← Finset.sum_filter, ← hfilter, Finset.sum_image]
  exact fun a _ b _ hab => M.nbr_inj f a b hab

private lemma pentagon_incidence (M : PlanarCubicMap) :
    (∑ f, (pentNeighbors M f : ℤ)) = 5 * ∑ f, countBit (isPentagon M f) := by
  simp only [pentNeighbors, finCount_eq]
  simp_rw [neighbor_sum M _ (fun v => countBit (isPentagon M v))]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [fun f => M.adj_symm f v]
  rw [← neighbor_sum M v (fun _ => countBit (isPentagon M v))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hv : M.sides v = 5
  · simp [hv]
  · have hn : isPentagon M v = false := Bool.eq_false_iff.mpr (mt (pent_eq M v).mp hv)
    simp [countBit, hn]

private lemma unavoidable_edge (M : PlanarCubicMap) (h : noSmallFaces M) :
    ∃ u v : Fin M.F, M.adj u v = true ∧ M.sides u = 5 ∧ M.sides v ≤ 6 := by
  by_contra hn
  have hlarge (u v : Fin M.F) (ha : M.adj u v = true) (hp : M.sides u = 5) :
      7 ≤ M.sides v := by
    by_contra! hsmall
    exact hn ⟨u, v, ha, hp, by omega⟩
  have hind (u v : Fin M.F) (ha : M.adj u v = true) (hp : M.sides u = 5) :
      M.sides v ≠ 5 := by
    have := hlarge u v ha hp
    omega
  have hbound (f : Fin M.F) : (pentNeighbors M f : ℤ) ≤ 3 * (M.sides f - 6 : ℕ) := by
    by_cases hf : 7 ≤ M.sides f
    · have hc := independent_neighbors M hind f (by omega)
      omega
    · have hno (k : Fin (M.sides f)) : isPentagon M (M.nbr f k) = false := by
        apply Bool.eq_false_iff.mpr
        intro hp
        have ha : M.adj (M.nbr f k) f = true := by
          rw [M.adj_symm]
          exact (M.adj_iff _ _).mpr ⟨k, rfl⟩
        exact hf (hlarge _ _ ha ((pent_eq M _).mp hp))
      simp [pentNeighbors, finCount_eq, hno, countBit]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hbound f)
  rw [pentagon_incidence, ← Finset.mul_sum, euler_pentagons M h] at hsum
  norm_cast at hsum
  omega

private def tableAdj {n d : ℕ} (nbr : Fin n → Fin d → Fin n) (u v : Fin n) : Bool :=
  (List.ofFn (nbr u)).contains v

private def regularMap {n d : ℕ} (nbr : Fin n → Fin d → Fin n) (hpos : 1 ≤ d)
    (hs : ∀ u v, tableAdj nbr u v = tableAdj nbr v u)
    (hr : ∀ u, tableAdj nbr u u = false)
    (hi : ∀ f, Function.Injective (nbr f))
    (hc : ∀ f (k : Fin d),
      tableAdj nbr (nbr f k) (nbr f ⟨(k.val + 1) % d, Nat.mod_lt _ hpos⟩) = true)
    (he : finSum n (fun _ => (6 : ℤ) - d) = 12) : PlanarCubicMap where
  F := n
  sides _ := d
  adj := tableAdj nbr
  nbr := nbr
  sides_pos _ := hpos
  adj_symm := hs
  adj_irrefl := hr
  nbr_inj f _ _ hab := hi f hab
  adj_iff _ _ := List.contains_iff_mem.trans List.mem_ofFn
  trivalent_cycle := hc
  euler := he

private def cubeNbr : Fin 6 → Fin 4 → Fin 6 :=
  ![![2, 4, 3, 5],
    ![2, 4, 3, 5],
    ![0, 4, 1, 5],
    ![0, 4, 1, 5],
    ![0, 2, 1, 3],
    ![0, 2, 1, 3]]

-- In the dual, 0 and 11 are the poles and 1–5 and 6–10 are the two rings.
private def dodecahedronNbr : Fin 12 → Fin 5 → Fin 12 :=
  ![![1, 2, 3, 4, 5],
    ![0, 2, 6, 10, 5],
    ![0, 3, 7, 6, 1],
    ![0, 4, 8, 7, 2],
    ![0, 5, 9, 8, 3],
    ![0, 1, 10, 9, 4],
    ![11, 10, 1, 2, 7],
    ![11, 6, 2, 3, 8],
    ![11, 7, 3, 4, 9],
    ![11, 8, 4, 5, 10],
    ![11, 9, 5, 1, 6],
    ![6, 7, 8, 9, 10]]

private def cube : PlanarCubicMap :=
  regularMap cubeNbr (by decide)
    (by decide) (by decide)
    (by
      change ∀ f a b, cubeNbr f a = cubeNbr f b → a = b
      decide)
    (by decide) (by decide)

private def dodecahedron : PlanarCubicMap :=
  regularMap dodecahedronNbr (by decide)
    (by decide) (by decide)
    (by
      change ∀ f a b, dodecahedronNbr f a = dodecahedronNbr f b → a = b
      decide)
    (by decide) (by decide)

private lemma pentagon_lower (M : PlanarCubicMap) (h : noSmallFaces M) :
    12 ≤ finCount M.F (isPentagon M) := by
  have he := euler_pentagons M h
  have hcount := finCount_eq M.F (isPentagon M)
  omega

end OMA.Aux_mo_180600

theorem OMA.solution : type_of% @OMA.S_mo_180600.main := by
  open OMA.Aux_mo_180600 in
  refine ⟨face_small, pentagon_lower, independent_neighbors, unavoidable_edge, ?_, ?_⟩
  · exact ⟨OMA.Aux_mo_180600.cube, rfl, fun _ => rfl⟩
  · refine ⟨OMA.Aux_mo_180600.dodecahedron, rfl, fun _ => Nat.le_refl 5, by decide, ?_⟩
    intro u v _ hv
    have h : OMA.Aux_mo_180600.dodecahedron.sides v = 5 := rfl
    omega
