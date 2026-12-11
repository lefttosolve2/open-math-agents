import SealedSevenOwners
import SealedSevenSplitConfig
import SealedTwoInteriorConfig
import SealedSixClass
open Set OMA.S_oeis_a290653
namespace TriLower

theorem seven_two_boundary_intervals {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSevenOwners b f T i j)
    (dis : ∀ x y, x≠y → Disjoint (interior (T x)) (interior (T y)))
    (clip : ∀ v, v∉range f → ∀ U : UpTriangle b (T v), ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l)
    (rside : G.R.a i=0) (pwidth : G.P.g=1-t i-t k) (split : G.Q.g+G.R.g=1-t j-t k) :
    Nonempty (SealedSevenSplitConfig b t f T i j k) := by
  have pc := boundary_interval_geometry G.P ij.symm jk ik (clip _ G.pout _) G.pface
  have qc := boundary_interval_geometry G.Q ij ik jk (clip _ G.qout _) G.qface
  have rc := boundary_interval_geometry G.R ij ik jk (clip _ G.rout _) rside
  have ap := lower_max_sum G.Q G.R (dis _ _ G.qr)
  rw [sum_at_three _ ij ik jk,G.qface,rside,max_self,zero_add,qc.2.2,rc.2.2] at ap
  rcases boundary_split_numeric qc.1 rc.1 qc.2.1 rc.2.1 G.Q.pos G.R.pos (by linarith : G.Q.g+G.R.g=(1-t k)-t j) ap with s|s
  · exact ⟨⟨G.p,G.q,G.r,G.e,G.pout,G.qout,G.rout,G.eout,G.pq,G.pr,G.qr,G.pe,G.qe,G.re,G.P,G.Q,G.R,G.E,G.inward,
      by linarith [pc.1,pc.2.1],G.pface,pwidth,s.1,G.qface,s.2.1,rside,s.2.2,G.exhaust⟩⟩
  · refine ⟨⟨G.p,G.r,G.q,G.e,G.pout,G.rout,G.qout,G.eout,G.pr,G.pq,G.qr.symm,G.pe,G.re,G.qe,G.P,G.R,G.Q,G.E,G.inward,
      by linarith [pc.1,pc.2.1],G.pface,pwidth,s.1,rside,s.2.1,G.qface,s.2.2,?_⟩⟩
    intro z hz
    have hh := G.exhaust z hz
    clear * - hh
    tauto

def SealedSevenOwners.swap {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j : Fin 3} (G : SealedSevenOwners b f T i j) :
    SealedSevenOwners b f T j i where
  p := G.q
  q := G.p
  r := G.r
  e := G.e
  P := G.Q
  Q := G.P
  R := G.R
  E := G.E
  inward := G.inward
  pout := G.qout
  qout := G.pout
  rout := G.rout
  eout := G.eout
  pq := G.pq.symm
  pr := G.qr
  qr := G.pr
  pe := G.qe
  qe := G.pe
  re := G.re
  pface := G.qface
  qface := G.pface
  exhaust := by
    intro z h
    have hh := G.exhaust z h
    clear * - hh
    tauto

theorem classify_sealed_seven {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSevenOwners b f T i j)
    (dis : ∀ x y, x≠y → Disjoint (interior (T x)) (interior (T y)))
    (clip : ∀ v, v∉range f → ∀ U : UpTriangle b (T v), ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l)
    (h0 : ∀ l,0<t l) (sat : t i+t j=1)
    (witness : ∃ (d : Fin n) (D : DownTriangle b (T d)), D.a i=t j ∧ D.a j=t i ∧ D.a k=D.g ∧ G.E.a k=D.g ∧ G.E.a i+G.E.g=t j ∧ G.E.a j=t i-D.g)
    (bal : ∀ a c d : Fin 3, a≠c → a≠d → c≠d →
      (if G.P.a a=0 then G.P.g else 0)+(if G.Q.a a=0 then G.Q.g else 0)+
      (if G.R.a a=0 then G.R.g else 0)=1-t c-t d) :
    Nonempty (SealedTwoInteriorConfig b t f T i j k) ∨ Nonempty (SealedSevenSplitConfig b t f T i j k) ∨
      Nonempty (SealedSevenSplitConfig b t f T j i k) := by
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
    exact Or.inr (Or.inl (seven_two_boundary_intervals ij ik jk G dis clip ri bj bi))
  by_cases rj : G.R.a j=0
  · simp only [if_neg ri,add_zero] at bi
    simp only [if_pos rj] at bj
    exact Or.inr (Or.inr (seven_two_boundary_intervals ij.symm jk ik G.swap dis clip rj bi bj))
  simp only [if_neg ri,add_zero] at bi
  simp only [if_neg rj,add_zero] at bj
  have ri' (l) : 0<G.R.a l := by
    have hs : l=i ∨ l=j ∨ l=k := by omega
    rcases hs with rfl|rfl|rfl
    · exact lt_of_le_of_ne (clip _ G.rout G.R l).1 (Ne.symm ri)
    · exact lt_of_le_of_ne (clip _ G.rout G.R l).1 (Ne.symm rj)
    · exact rk
  refine Or.inl ⟨⟨G.p,G.q,G.e,G.r,G.P,G.Q,G.E,G.R,G.pout,G.qout,G.eout,G.rout,G.pq,G.pe,G.qe,G.pr,G.qr,G.re.symm,
    ⟨by linarith [pc.1,pc.2.1,pc.2.2],G.pface,by linarith [pc.1,pc.2.1],bj⟩,
    ⟨G.qface,by linarith [qc.1,qc.2.1,qc.2.2],by linarith [qc.1,qc.2.1],bi⟩,G.inward,ri',witness,?_⟩⟩
  intro z hz
  have hh := G.exhaust z hz
  clear * - hh
  tauto
end TriLower
