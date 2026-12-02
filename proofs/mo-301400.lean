import OMAStatements.S_mo_301400
import Mathlib

namespace OMA.S_mo_301400.Sol

open OMA.S_mo_301400

theorem dist_two {V : Type} {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) (hn : ¬ G.Adj a c) : G.dist a c = 2 := by
  have h1 : G.dist a c ≤ 2 := by
    simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil))
  have hr : G.Reachable a c := ⟨SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil)⟩
  have h0 : G.dist a c ≠ 0 := by
    intro h
    exact hac ((hr.dist_eq_zero_iff).mp h)
  have h1' : G.dist a c ≠ 1 := by
    rw [Ne, SimpleGraph.dist_eq_one_iff_adj]; exact hn
  omega

theorem of_dist_two {V : Type} {G : SimpleGraph V} {a c : V} (h : G.dist a c = 2) :
    a ≠ c ∧ ¬ G.Adj a c := by
  constructor
  · rintro rfl; simp at h
  · intro hadj; rw [(SimpleGraph.dist_eq_one_iff_adj).mpr hadj] at h; exact absurd h (by norm_num)

def eidx (u v : Fin 4) : Fin 6 :=
  ([0, 0, 1, 2, 0, 0, 3, 4, 1, 3, 0, 5, 2, 4, 5, 0] : List (Fin 6)).getD (4 * u.val + v.val) 0

def fstE (k : Fin 6) : Fin 4 := ([0, 0, 0, 1, 1, 2] : List (Fin 4)).getD k.val 0
def sndE (k : Fin 6) : Fin 4 := ([1, 2, 3, 2, 3, 3] : List (Fin 4)).getD k.val 0

def tab : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 1,
  0, 1, 0, 1, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 8, 8, 10, 10, 8, 8, 10, 8, 0, 1, 2, 3, 0, 0, 0, 0, 0,
  1, 10, 3, 0, 1, 0, 0]

theorem ends : ∀ u v : Fin 4, u ≠ v → (fstE (eidx u v) = u ∧ sndE (eidx u v) = v) ∨
    (fstE (eidx u v) = v ∧ sndE (eidx u v) = u) := by
  decide

def code (b : Fin 6 → Bool) : ℕ :=
  (b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 8 * (b 3).toNat + 16 * (b 4).toNat +
    32 * (b 5).toNat

def adjB (b : Fin 6 → Bool) (u v : Fin 4) : Bool := decide (u ≠ v) && b (eidx u v)

def oriB (b : Fin 6 → Bool) (u v : Fin 4) : Bool :=
  adjB b u v && (if u < v then (tab.getD (code b) 0).testBit (eidx u v).val
    else !(tab.getD (code b) 0).testBit (eidx u v).val)

theorem check : ∀ b : Fin 6 → Bool, ∀ u v : Fin 4,
    (oriB b u v = true → adjB b u v = true) ∧
    (adjB b u v = true → (oriB b u v = true ↔ ¬ oriB b v u = true)) ∧
    ∀ c : Fin 4, oriB b u v = true → oriB b v c = true → u ≠ c → adjB b u c = true := by
  decide

theorem fin4 (H : SimpleGraph (Fin 4)) : ∃ O : Fin 4 → Fin 4 → Prop, IsOrientation H O ∧
    ∀ a b c, O a b → O b c → a ≠ c → H.Adj a c := by
  classical
  let b : Fin 6 → Bool := fun k => decide (H.Adj (fstE k) (sndE k))
  have hM : ∀ u v, H.Adj u v ↔ adjB b u v = true := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [adjB]
    · have hb : adjB b u v = decide (H.Adj (fstE (eidx u v)) (sndE (eidx u v))) := by
        simp [adjB, huv, b]
      rw [hb]
      rcases ends u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp
      · rw [h1, h2]; simp [SimpleGraph.adj_comm]
  refine ⟨fun u v => oriB b u v = true, ⟨fun u v h => (hM u v).2 ((check b u v).1 h),
    fun u v h => (check b u v).2.1 ((hM u v).1 h)⟩,
    fun a c d h1 h2 hne => (hM a d).2 ((check b a c).2.2 d h1 h2 hne)⟩

theorem pull {V W : Type} (f : V ↪ W) (G : SimpleGraph V)
    (h : ∃ O : W → W → Prop, IsOrientation (G.map f) O ∧
      ∀ a b c, O a b → O b c → a ≠ c → (G.map f).Adj a c) : ¬ ArrowsI3 G := by
  obtain ⟨O, ⟨hO1, hO2⟩, hO3⟩ := h
  intro hA
  obtain ⟨a, b, c, hab, hbc, hd⟩ := hA (fun u v => O (f u) (f v))
    ⟨fun u v huv => by simpa using hO1 _ _ huv,
     fun u v huv => hO2 _ _ (by simpa using huv)⟩
  obtain ⟨hne, hn⟩ := of_dist_two hd
  have := hO3 _ _ _ hab hbc (fun e => hne (f.injective e))
  simp at this
  exact hn this

theorem c5 : ArrowsI3 (SimpleGraph.cycleGraph 5) := by
  classical
  intro O ⟨hO1, hO2⟩
  by_contra hcon
  push Not at hcon
  have hadj : ∀ i j : Fin 5, j = i + 1 → (SimpleGraph.cycleGraph 5).Adj i j := by
    intro i j h; subst h; fin_cases i <;> simp [SimpleGraph.cycleGraph_adj] <;> decide
  have hfar : ∀ i j k : Fin 5, j = i + 1 → k = j + 1 →
      (SimpleGraph.cycleGraph 5).dist i k = 2 ∧ (SimpleGraph.cycleGraph 5).dist k i = 2 := by
    intro i j k hj hk
    have h1 := hadj i j hj
    have h2 := hadj j k hk
    have hne : i ≠ k := by subst hj hk; fin_cases i <;> decide
    have hn : ¬ (SimpleGraph.cycleGraph 5).Adj i k := by
      subst hj hk; fin_cases i <;> simp [SimpleGraph.cycleGraph_adj] <;> decide
    exact ⟨dist_two h1 h2 hne hn, dist_two h2.symm h1.symm hne.symm (fun e => hn e.symm)⟩
  have key : ∀ i j k : Fin 5, j = i + 1 → k = j + 1 →
      (O i j → ¬ O j k) ∧ (¬ O i j → O j k) := by
    intro i j k hj hk
    obtain ⟨d1, d2⟩ := hfar i j k hj hk
    have a1 := hadj i j hj
    have a2 := hadj j k hk
    refine ⟨fun h1 h2 => hcon i j k h1 h2 d1, fun h1 => ?_⟩
    have r1 : O j i := by
      by_contra h; exact h1 ((hO2 i j a1).2 h)
    by_contra h2
    have r2 : O k j := by
      by_contra h; exact h2 ((hO2 j k a2).2 h)
    exact hcon k j i r2 r1 d2
  have k0 := key 0 1 2 rfl rfl
  have k1 := key 1 2 3 rfl rfl
  have k2 := key 2 3 4 rfl rfl
  have k3 := key 3 4 0 rfl rfl
  have k4 := key 4 0 1 rfl rfl
  tauto

end OMA.S_mo_301400.Sol

theorem OMA.solution : type_of% @OMA.S_mo_301400.main := by
  refine ⟨OMA.S_mo_301400.Sol.c5, fun k hk G => ?_⟩
  exact OMA.S_mo_301400.Sol.pull (Fin.castLEEmb (by omega : k ≤ 4)) G
    (OMA.S_mo_301400.Sol.fin4 _)
