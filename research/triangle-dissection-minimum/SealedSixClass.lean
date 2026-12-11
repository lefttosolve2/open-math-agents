import SealedSixOwners
import SealedInteriorConfig
import SealedSplitConfig
open Set OMA.S_oeis_a290653
namespace TriLower

theorem boundary_interval_geometry {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {T : Set Plane} (U : UpTriangle b T) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (clip : ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l) (face : U.a i=0) :
    t j≤U.a k ∧ U.a k+U.g≤1-t k ∧ U.a j=1-U.a k-U.g := by
  have s := U.sum_lower
  rw [sum_at_three _ ij ik jk,face] at s
  exact ⟨by linarith [(clip j).2],(clip k).2,by linarith⟩

theorem boundary_split_numeric {x y w v lo hi : ℝ} (xl : lo≤x) (yl : lo≤y)
    (xh : x+w≤hi) (yh : y+v≤hi) (wp : 0<w) (vp : 0<v) (fill : w+v=hi-lo)
    (apart : 1 ≤ max (1-x-w) (1-y-v)+max x y) :
    (x=lo ∧ y=lo+w ∧ y+v=hi) ∨ (y=lo ∧ x=lo+v ∧ x+w=hi) := by
  rcases le_total x y with xy|yx
  · left
    rw [max_eq_right xy] at apart
    rcases le_total (1-x-w) (1-y-v) with h|h
    · rw [max_eq_right h] at apart; linarith
    · rw [max_eq_left h] at apart; exact ⟨by linarith,by linarith,by linarith⟩
  · right
    rw [max_eq_left yx] at apart
    rcases le_total (1-x-w) (1-y-v) with h|h
    · rw [max_eq_right h] at apart; exact ⟨by linarith,by linarith,by linarith⟩
    · rw [max_eq_left h] at apart; linarith

theorem two_boundary_intervals {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSixOwners b f T i j)
    (dis : ∀ x y, x≠y → Disjoint (interior (T x)) (interior (T y)))
    (clip : ∀ v, v∉range f → ∀ U : UpTriangle b (T v), ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l)
    (rside : G.R.a i=0) (pwidth : G.P.g=1-t i-t k) (split : G.Q.g+G.R.g=1-t j-t k) :
    Nonempty (SealedSplitConfig b t f T i j k) := by
  have pc := boundary_interval_geometry G.P ij.symm jk ik (clip _ G.pout _) G.pface
  have qc := boundary_interval_geometry G.Q ij ik jk (clip _ G.qout _) G.qface
  have rc := boundary_interval_geometry G.R ij ik jk (clip _ G.rout _) rside
  have ap := lower_max_sum G.Q G.R (dis _ _ G.qr)
  rw [sum_at_three _ ij ik jk,G.qface,rside,max_self,zero_add,qc.2.2,rc.2.2] at ap
  rcases boundary_split_numeric qc.1 rc.1 qc.2.1 rc.2.1 G.Q.pos G.R.pos (by linarith : G.Q.g+G.R.g=(1-t k)-t j) ap with s|s
  · exact ⟨⟨G.p,G.q,G.r,G.pout,G.qout,G.rout,G.pq,G.pr,G.qr,G.P,G.Q,G.R,
      by linarith [pc.1,pc.2.1],G.pface,pwidth,s.1,G.qface,s.2.1,rside,s.2.2,G.exhaust⟩⟩
  · refine ⟨⟨G.p,G.r,G.q,G.pout,G.rout,G.qout,G.pr,G.pq,G.qr.symm,G.P,G.R,G.Q,
      by linarith [pc.1,pc.2.1],G.pface,pwidth,s.1,rside,s.2.1,G.qface,s.2.2,?_⟩⟩
    intro z hz
    rcases G.exhaust z hz with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

def SealedSixOwners.swap {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j : Fin 3} (G : SealedSixOwners b f T i j) :
    SealedSixOwners b f T j i where
  p := G.q
  q := G.p
  r := G.r
  P := G.Q
  Q := G.P
  R := G.R
  pout := G.qout
  qout := G.pout
  rout := G.rout
  pq := G.pq.symm
  pr := G.qr
  qr := G.pr
  pface := G.qface
  qface := G.pface
  exhaust := by
    intro z h
    rcases G.exhaust z h with e|e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr e))

theorem classify_sealed_six {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSixOwners b f T i j)
    (dis : ∀ x y, x≠y → Disjoint (interior (T x)) (interior (T y)))
    (clip : ∀ v, v∉range f → ∀ U : UpTriangle b (T v), ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l)
    (h0 : ∀ l,0<t l) (sat : t i+t j=1)
    (bal : ∀ a c d : Fin 3, a≠c → a≠d → c≠d →
      (if G.P.a a=0 then G.P.g else 0)+(if G.Q.a a=0 then G.Q.g else 0)+
      (if G.R.a a=0 then G.R.g else 0)=1-t c-t d) :
    Nonempty (SealedInteriorConfig b t f T i j k) ∨ Nonempty (SealedSplitConfig b t f T i j k) ∨
      Nonempty (SealedSplitConfig b t f T j i k) := by
  classical
  have pc := boundary_interval_geometry G.P ij.symm jk ik (clip _ G.pout _) G.pface
  have qc := boundary_interval_geometry G.Q ij ik jk (clip _ G.qout _) G.qface
  have posP : G.P.a i≠0 := by linarith [pc.2.1, pc.2.2,h0 k]
  have posQ : G.Q.a j≠0 := by linarith [qc.2.1, qc.2.2,h0 k]
  have bi := bal i j k ij ik jk
  have bj := bal j i k ij.symm jk ik
  simp only [if_neg posP,G.qface,if_true,zero_add] at bi
  simp only [G.pface,if_true,if_neg posQ,add_zero] at bj
  have rr := G.R.sum_lower
  rw [sum_at_three _ ij ik jk] at rr
  have rk : 0<G.R.a k := by linarith [(clip _ G.rout G.R i).2,(clip _ G.rout G.R j).2,G.R.pos]
  by_cases ri : G.R.a i=0
  · have rj : G.R.a j≠0 := by linarith [(clip _ G.rout G.R k).2,h0 k]
    simp only [if_pos ri] at bi
    simp only [if_neg rj,add_zero] at bj
    exact Or.inr (Or.inl (two_boundary_intervals ij ik jk G dis clip ri bj bi))
  by_cases rj : G.R.a j=0
  · simp only [if_neg ri,add_zero] at bi
    simp only [if_pos rj] at bj
    exact Or.inr (Or.inr (two_boundary_intervals ij.symm jk ik G.swap dis clip rj bi bj))
  simp only [if_neg ri,add_zero] at bi
  simp only [if_neg rj,add_zero] at bj
  refine Or.inl ⟨⟨G.p,G.q,G.r,G.P,G.Q,G.R,G.pout,G.qout,G.rout,G.pq,G.pr,G.qr,
    ⟨by linarith [pc.1,pc.2.1,pc.2.2],G.pface,by linarith [pc.1,pc.2.1],bj⟩,
    ⟨G.qface,by linarith [qc.1,qc.2.1,qc.2.2],by linarith [qc.1,qc.2.1],bi⟩,?_,G.exhaust⟩⟩
  intro l
  have hs : l=i ∨ l=j ∨ l=k := by omega
  rcases hs with rfl|rfl|rfl
  · exact lt_of_le_of_ne (clip _ G.rout G.R l).1 (Ne.symm ri)
  · exact lt_of_le_of_ne (clip _ G.rout G.R l).1 (Ne.symm rj)
  · exact rk
end TriLower
