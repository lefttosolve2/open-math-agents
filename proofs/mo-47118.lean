import OMAStatements.S_mo_47118
import Mathlib

namespace OMA.P_mo_47118

open OMA.S_mo_47118

/-- The trivial group bundle `ℝ × ℤ/2` over `ℝ` (the second factor is `Bool` with `xor`). -/
def bundle : TopGroupoid ℝ (ℝ × Bool) where
  src := Prod.fst
  tgt := Prod.fst
  ident := fun x => (x, false)
  comp := fun g f => (f.1, xor g.2 f.2)
  inv := id
  src_ident := fun _ => rfl
  tgt_ident := fun _ => rfl
  src_comp := fun _ _ _ => rfl
  tgt_comp := fun _ _ h => h.symm
  ident_comp := fun f => by simp
  comp_ident := fun f => by simp
  assoc := fun h g f _ _ => by simp
  src_inv := fun _ => rfl
  tgt_inv := fun _ => rfl
  inv_comp := fun f => by simp
  comp_inv := fun f => by simp
  continuous_src := continuous_fst
  continuous_tgt := continuous_fst
  continuous_ident := continuous_id.prodMk continuous_const
  continuous_inv := continuous_id
  continuousOn_comp := by
    apply Continuous.continuousOn
    exact continuous_snd.fst.prodMk
      ((continuous_of_discreteTopology (f := fun q : Bool × Bool => xor q.1 q.2)).comp
        (continuous_fst.snd.prodMk continuous_snd.snd))

/-- The normal subgroupoid which is trivial away from `0` and everything over `0`. -/
def subN : TDNormalSubgroupoid bundle where
  carrier := {p | p.2 = false ∨ p.1 = 0}
  ident_mem := fun _ => Or.inl rfl
  comp_mem := by
    rintro m n hm hn hmn
    change m.1 = n.1 at hmn
    change xor m.2 n.2 = false ∨ n.1 = 0
    rcases hn with hn | hn
    · rcases hm with hm | hm
      · left; simp [hm, hn]
      · right; rw [← hmn, hm]
    · right; exact hn
  inv_mem := fun _ h => h
  totallyDisconnected := fun _ _ => rfl
  normal := by
    rintro g n hn hgn
    change n.1 = g.1 at hgn
    change xor (xor g.2 n.2) g.2 = false ∨ g.1 = 0
    rcases hn with hn | hn
    · left; simp [hn]
    · right; rw [← hgn, hn]

/-- An invariant of the coset classes. -/
noncomputable def inv0 (p : ℝ × Bool) : Bool := if p.1 = 0 then false else p.2

lemma inv0_resp (g h : ℝ × Bool) (hr : cosetRel bundle subN g h) : inv0 g = inv0 h := by
  obtain ⟨n, hn, hgn, rfl⟩ := hr
  change n.1 = g.1 at hgn
  change inv0 g = inv0 (n.1, xor g.2 n.2)
  rcases hn with hn | hn
  · simp [inv0, hn, hgn]
  · have hg : g.1 = 0 := by rw [← hgn, hn]
    simp [inv0, hn, hg]

lemma not_open : ¬ IsOpenMap (Quot.mk (cosetRel bundle subN)) := by
  intro hopen
  set q := Quot.mk (cosetRel bundle subN) with hq
  have hU : IsOpen {p : ℝ × Bool | p.2 = false} :=
    isOpen_discrete ({false} : Set Bool) |>.preimage continuous_snd
  have hV : IsOpen (q ⁻¹' (q '' {p : ℝ × Bool | p.2 = false})) :=
    continuous_quot_mk.isOpen_preimage _ (hopen _ hU)
  have hS : IsOpen {x : ℝ | ((x, true) : ℝ × Bool) ∈ q ⁻¹' (q '' {p : ℝ × Bool | p.2 = false})} :=
    hV.preimage (continuous_id.prodMk continuous_const)
  have h0 : (0 : ℝ) ∈ {x : ℝ | ((x, true) : ℝ × Bool) ∈ q ⁻¹' (q '' {p : ℝ × Bool | p.2 = false})} := by
    refine ⟨((0 : ℝ), false), rfl, ?_⟩
    apply Quot.sound
    exact ⟨((0 : ℝ), true), Or.inr rfl, rfl, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS 0 h0
  have hx : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨u, hu, hqu⟩ := hball hx
  have key := congrArg (Quot.lift inv0 inv0_resp) hqu
  simp only [hq] at key
  change inv0 u = inv0 (ε / 2, true) at key
  have hne : (ε / 2 : ℝ) ≠ 0 := (half_pos hε).ne'
  have hu' : u.2 = false := hu
  have : inv0 u = false := by
    unfold inv0
    split_ifs
    · rfl
    · exact hu'
  rw [this] at key
  simp [inv0, hne] at key

end OMA.P_mo_47118

theorem OMA.solution : type_of% @OMA.S_mo_47118.main :=
  ⟨ℝ, ℝ × Bool, inferInstance, inferInstance, OMA.P_mo_47118.bundle, OMA.P_mo_47118.subN,
    OMA.P_mo_47118.not_open⟩
