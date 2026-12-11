import OMAStatements.S_mo_269689
import Mathlib

-- Problem: mo-269689
-- Upstream: https://mathoverflow.net/questions/269689
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_269689
open OMA.S_mo_269689
open scoped BigOperators

lemma sf {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

lemma dot_sub {d : Nat} (a b v : Lat d) :
    dot (fun j => a j - b j) v = dot a v - dot b v := by
  simp only [dot, sf, sub_mul, Finset.sum_sub_distrib]

lemma dot_lin {d n : Nat} (m v : Lat d) (r : Fin n → Lat d)
    (q : Int) (w : Fin n → Int)
    (h : ∀ j, q * v j = sumFin (fun i => w i * r i j)) :
    q * dot m v = sumFin (fun i => w i * dot m (r i)) := by
  simp only [sf] at h
  simp only [dot, sf]
  calc
    q * (∑ j, m j * v j) = ∑ j, m j * (q * v j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, m j * (∑ i, w i * r i j) := by simp only [h]
    _ = ∑ j, ∑ i, m j * (w i * r i j) := by simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, m j * (w i * r i j) := Finset.sum_comm
    _ = ∑ i, w i * (∑ j, m j * r i j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

lemma height_eq {d : Nat} {s : Cone d} {m v : Lat d}
    (hm : IsGorensteinDatum s m) (q : Nat) (w : Fin s.numRays → Nat)
    (h : ∀ j, (q : Int) * v j = sumFin (fun i => (w i : Int) * s.rays i j)) :
    (q : Int) * dot m v = sumFin (fun i => (w i : Int)) := by
  rw [dot_lin m v s.rays (q : Int) (fun i => (w i : Int)) h]
  change ∀ i, dot m (s.rays i) = 1 at hm
  simp only [hm, mul_one]

lemma ray_in {d : Nat} {s : Cone d} {v : Lat d} (h : RayInCone s v) :
    InCone s v := by
  classical
  obtain ⟨i, rfl⟩ := h
  refine ⟨1, (fun k => if k = i then 1 else 0), by omega, ?_⟩
  intro j
  simp [sf, apply_ite]

lemma ray_height {d : Nat} {s : Cone d} {m v : Lat d}
    (hm : IsGorensteinDatum s m) (h : RayInCone s v) : dot m v = 1 := by
  obtain ⟨i, rfl⟩ := h
  exact hm i

lemma height_pos {d : Nat} {s : Cone d} {m v : Lat d}
    (hm : IsGorensteinDatum s m) (hv : InCone s v) (hn : IsNonzero v) :
    1 ≤ dot m v := by
  obtain ⟨q, w, hq, h⟩ := hv
  have hq' : 0 < (q : Int) := by exact_mod_cast hq
  have he := height_eq hm q w h
  rw [sf] at he
  by_contra! hneg
  have h0 : (∑ i, (w i : Int)) ≤ 0 := by
    rw [← he]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq') (by omega)
  have hw (i : Fin s.numRays) : w i = 0 := by
    have hi : (w i : Int) ≤ ∑ k, (w k : Int) :=
      Finset.single_le_sum (fun k _ => Int.natCast_nonneg (w k)) (Finset.mem_univ i)
    omega
  obtain ⟨j, hj⟩ := hn
  have hz := h j
  simp [hw, sf] at hz
  exact hj (hz.resolve_left (Nat.ne_of_gt hq))

lemma self_in {d : Nat} (F : GorensteinFan d) (r : Fin F.numRays) :
    InCone (F.cones (F.rayCone r)) (F.rayGen r) := ray_in (F.rayInCone r)

lemma rel_height {d : Nat} {F G : GorensteinFan d} (φ : FanRefinement F G)
    (r : Fin G.numRays) (c : Fin F.numCones) (h : InCone (F.cones c) (G.rayGen r)) :
    relCanCoeff φ r = dot (F.antiCanDatum c) (G.rayGen r) - 1 := by
  unfold relCanCoeff pullbackCanCoeff
  rw [F.compatible _ _ _ (φ.refines _ _ (self_in G r)) h]
  ring

lemma datum_eq {d : Nat} {F G : GorensteinFan d} (φ : FanRefinement F G)
    (c : Fin G.numCones) (r : Fin G.numRays)
    (hr : RayInCone (G.cones c) (G.rayGen r)) :
    dot (relCanCartierDatum φ c) (G.rayGen r) = relCanCoeff φ r := by
  rw [rel_height φ r (φ.coneMap c) (φ.refines _ _ (ray_in hr))]
  unfold relCanCartierDatum
  rw [dot_sub, ray_height (G.gorenstein c) hr]

lemma datum_compat {d : Nat} {F G : GorensteinFan d} (φ : FanRefinement F G)
    (c e : Fin G.numCones) (v : Lat d) (hc : InCone (G.cones c) v)
    (he : InCone (G.cones e) v) :
    dot (relCanCartierDatum φ c) v = dot (relCanCartierDatum φ e) v := by
  unfold relCanCartierDatum
  rw [dot_sub, dot_sub, F.compatible _ _ _ (φ.refines _ _ hc) (φ.refines _ _ he),
    G.compatible _ _ _ hc he]

lemma part_one : Part1 := by
  intro d F G φ r c hr
  have hh := rel_height φ r c hr
  refine ⟨hh, ?_, ?_⟩
  · intro q w hq hw
    have he := height_eq (F.gorenstein c) q w hw
    constructor <;> rw [hh] <;> linarith
  · intro h
    have he := height_eq (F.gorenstein c) 1 (fun _ => 1) (by simpa using h)
    rw [hh]
    simp [sf] at he
    omega

lemma part_two : Part2 := by
  intro d F G φ
  refine ⟨?_, ?_, datum_eq φ, datum_compat φ⟩
  · intro r s h
    have hi : InCone (F.cones (F.rayCone s)) (G.rayGen r) := by
      rw [h]
      exact self_in F s
    rw [rel_height φ r _ hi, h, ray_height (F.gorenstein _) (F.rayInCone s)]
    norm_num
  · intro r
    have hi := φ.refines _ _ (self_in G r)
    rw [rel_height φ r _ hi]
    have hp := height_pos (F.gorenstein _) hi (G.rayNonzero r)
    omega

lemma part_three : Part3 := by
  intro d F G φ r c hr
  rw [rel_height φ r c hr]
  constructor
  · omega
  · constructor
    · intro hh
      obtain ⟨q,w,hq,hw⟩ := hr
      have h := height_eq (F.gorenstein c) q w hw
      have hh' : dot (F.antiCanDatum c) (G.rayGen r) = 1 := by omega
      rw [hh', mul_one] at h
      exact ⟨q,w,hq,h,hw⟩
    · rintro ⟨q,w,hq,hs,hw⟩
      have h := height_eq (F.gorenstein c) q w hw
      rw [← hs] at h
      have hq' : (q : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
      have hh : dot (F.antiCanDatum c) (G.rayGen r) = 1 := by
        exact mul_left_cancel₀ hq' (h.trans (mul_one _).symm)
      omega

lemma part_four : Part4 := by
  intro d F G H φ ψ r
  let c := ψ.coneMap (H.rayCone r)
  let v := H.rayGen r
  have hc : InCone (G.cones c) v := ψ.refines _ _ (self_in H r)
  have hf : InCone (F.cones (φ.coneMap c)) v := φ.refines _ _ hc
  have h1 := rel_height (φ.comp ψ) r _ hf
  have h2 := rel_height ψ r _ hc
  have he : relCanCoeff (φ.comp ψ) r =
      relCanCoeff ψ r + dot (relCanCartierDatum φ c) v := by
    rw [h1, h2]
    unfold relCanCartierDatum
    change dot (F.antiCanDatum (φ.coneMap c)) v - 1 =
      dot (G.antiCanDatum c) v - 1 + dot (fun j => F.antiCanDatum (φ.coneMap c) j - G.antiCanDatum c j) v
    rw [dot_sub]
    ring
  refine ⟨he, ?_, ?_⟩
  · have hp (i : Fin (G.cones c).numRays) :
        0 ≤ dot (relCanCartierDatum φ c) ((G.cones c).rays i) := by
      have hr : RayInCone (G.cones c) ((G.cones c).rays i) := ⟨i,rfl⟩
      have hn : IsNonzero ((G.cones c).rays i) := by
        unfold IsNonzero
        by_contra! hz
        have hh := G.gorenstein c i
        simp [dot, sf, hz] at hh
      have hpos := height_pos (F.gorenstein (φ.coneMap c)) (φ.refines _ _ (ray_in hr)) hn
      unfold relCanCartierDatum
      rw [dot_sub, G.gorenstein c i]
      omega
    obtain ⟨q,w,hq,hw⟩ := hc
    have hl := dot_lin (relCanCartierDatum φ c) v (G.cones c).rays (q : Int)
      (fun i => (w i : Int)) hw
    rw [sf] at hl
    have hs : 0 ≤ ∑ i, (w i : Int) * dot (relCanCartierDatum φ c) ((G.cones c).rays i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (Int.natCast_nonneg _) (hp i))
    have hq' : 0 < (q : Int) := by exact_mod_cast hq
    have hn : 0 ≤ dot (relCanCartierDatum φ c) v :=
      nonneg_of_mul_nonneg_right (hl.symm ▸ hs) hq'
    omega
  · intro e q w idx hq hi hw
    have hce : InCone (G.cones e) v := ⟨q,w,hq,hw⟩
    have hd := datum_compat φ c e v hc hce
    rw [he, hd, mul_add, dot_lin (relCanCartierDatum φ e) v (G.cones e).rays (q : Int)
      (fun i => (w i : Int)) hw]
    congr 1
    apply congrArg sumFin
    funext i
    rw [← hi i, datum_eq φ e (idx i) ⟨i, (hi i).symm⟩]

end OMA.Aux_mo_269689

theorem OMA.solution : type_of% @OMA.S_mo_269689.main := by
  exact ⟨OMA.Aux_mo_269689.part_one, OMA.Aux_mo_269689.part_two,
    OMA.Aux_mo_269689.part_three, OMA.Aux_mo_269689.part_four⟩
