import OMAReductions.R_oeis_a300012_R1

namespace PrimeTour
def Adj (u v : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (v+1 = (u+1)*p ∨ u+1 = (v+1)*p)
def Smooth (q n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q

/-- Multiply both endpoints by a fresh prime, then connect within that copy of
the smooth numbers. Every internal vertex is divisible by the fresh prime. -/
theorem bridge (q x z : ℕ) (hq : q.Prime) (hx : Smooth q (x+1)) (hz : Smooth q (z+1)) :
    ∃ V : List ℕ, V.Nodup ∧ V.IsChain Adj ∧
      (∀ a ∈ V.head?, Adj x a) ∧ (∀ a ∈ V.getLast?, Adj a z) ∧ V ≠ [] ∧
      ∀ a ∈ V, q ∣ a+1 ∧ Smooth q (a+1) := by
  classical
  let X := {n : ℕ // 0 < n ∧ Smooth q n}
  let G : SimpleGraph X := SimpleGraph.fromRel (fun a b => ∃ p : ℕ, p.Prime ∧ b.val = a.val*p)
  let base : X := ⟨1, by decide, fun _ hp hd => (hp.not_dvd_one hd).elim⟩
  have reach (a : X) : G.Reachable base a := by
    induction a using (measure (fun a : X => a.val)).wf.induction with
    | h a ih =>
      by_cases he : a.val = 1
      · have e : a = base := Subtype.ext he
        subst a; exact SimpleGraph.Reachable.refl _
      · let p := a.val.minFac
        have hp : p.Prime := Nat.minFac_prime he
        have hd : p ∣ a.val := Nat.minFac_dvd _
        let b : X := ⟨a.val / p, Nat.div_pos (Nat.le_of_dvd a.property.1 hd) hp.pos,
          fun l hl hld => a.property.2 l hl (hld.trans (Nat.div_dvd_of_dvd hd))⟩
        have lt : b.val < a.val := Nat.div_lt_self a.property.1 hp.one_lt
        have edge : G.Adj b a := ⟨fun e => lt.ne (congrArg Subtype.val e),
          Or.inl ⟨p,hp,(Nat.div_mul_cancel hd).symm⟩⟩
        exact (ih b lt).trans edge.reachable
  let u : X := ⟨x+1, by omega, hx⟩
  let v : X := ⟨z+1, by omega, hz⟩
  obtain ⟨w⟩ := (reach u).symm.trans (reach v)
  let P := w.toPath
  let f (s : X) := s.val*q - 1
  have fs (s : X) : f s + 1 = s.val*q := by
    have := Nat.mul_pos s.property.1 hq.pos
    dsimp [f]; omega
  have fi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    exact (fs a).symm.trans ((congrArg (·+1) he).trans (fs b))
  refine ⟨P.val.support.map f,P.property.support_nodup.map fi,?_,?_,?_,?_,?_⟩
  · apply List.isChain_map_of_isChain f _ P.val.isChain_adj_support
    intro a b hab
    rcases hab.2 with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · exact ⟨p,hp,Or.inl (by rw [fs,fs,he]; ring)⟩
    · exact ⟨p,hp,Or.inr (by rw [fs,fs,he]; ring)⟩
  · have hhead : P.val.support.head? = some u := by
      rw [List.head?_eq_some_head P.val.support_ne_nil,P.val.head_support]
    intro a ha
    have he : a = f u := by simpa [hhead,eq_comm] using ha
    subst a
    exact ⟨q,hq,Or.inl (fs u)⟩
  · have hlast : P.val.support.getLast? = some v := by
      rw [List.getLast?_eq_some_getLast P.val.support_ne_nil,P.val.getLast_support]
    intro a ha
    have he : a = f v := by simpa [hlast,eq_comm] using ha
    subst a
    exact ⟨q,hq,Or.inr (fs v)⟩
  · simpa using P.val.support_ne_nil
  · intro a ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    rw [fs]
    refine ⟨dvd_mul_left _ _,?_⟩
    intro p hp hd
    exact (hp.dvd_mul.mp hd).elim (s.property.2 p hp) (Nat.le_of_dvd hq.pos)

def Good (L : List ℕ) : Prop := L ≠ [] ∧ L.Nodup ∧ L.IsChain Adj ∧
  ∀ i (hi : i < L.length), Smooth (Nat.nth Nat.Prime i) (L[i]+1)

/-- The index bound already provides a prime absent from the full old path. -/
theorem hit {L : List ℕ} (hL : Good L) (z : ℕ) (hle : z ≤ L.length) :
    ∃ B : List ℕ, Good B ∧ L <+: B ∧ z ∈ B := by
  classical
  by_cases used : z ∈ L
  · exact ⟨L,hL,⟨[],by simp⟩,used⟩
  obtain ⟨hn,hnd,hchain,hbounds⟩ := hL
  let q := Nat.nth Nat.Prime L.length
  have prime := Nat.prime_nth_prime L.length
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have gap (i : ℕ) : i+2 ≤ Nat.nth Nat.Prime i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hj : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) := mono (by omega)
      omega
  have zlt : z+1 < q := by have := gap L.length; dsimp [q]; omega
  have old (x : ℕ) (hx : x ∈ L) : Smooth q (x+1) ∧ ¬ q ∣ x+1 := by
    obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hx
    subst x
    have hiq : Nat.nth Nat.Prime i < q := mono hi
    exact ⟨fun p hp hd => ((hbounds i hi p hp hd).trans hiq.le),
      fun hd => (Nat.not_le_of_gt hiq) (hbounds i hi q prime hd)⟩
  let x := L.getLast hn
  have last : L.getLast? = some x := List.getLast?_eq_some_getLast hn
  have xmem : x ∈ L := List.getLast_mem hn
  have zsmooth : Smooth q (z+1) := fun p _ hd => (Nat.le_of_dvd (by omega) hd).trans zlt.le
  obtain ⟨V,vnd,vc,vstart,vend,vne,vok⟩ := bridge q x z prime (old x xmem).1 zsmooth
  let tail := V ++ [z]
  have notz : z ∉ V := fun hz => (Nat.not_le_of_gt zlt) (Nat.le_of_dvd (by omega) (vok z hz).1)
  have tailnd : tail.Nodup := List.nodup_append.mpr ⟨vnd,by simp,by simpa using (show ∀ a ∈ V, a ≠ z from fun a ha e => notz (e ▸ ha))⟩
  have tailc : tail.IsChain Adj := by
    apply List.isChain_append.mpr
    exact ⟨vc,by simp,by simpa using vend⟩
  have tailok (a : ℕ) (ha : a ∈ tail) : Smooth q (a+1) ∧ a ∉ L := by
    rcases List.mem_append.mp ha with hv | hs
    · exact ⟨(vok a hv).2,fun hl => (old a hl).2 (vok a hv).1⟩
    · have he : a = z := by simpa using hs
      exact he ▸ ⟨zsmooth,used⟩
  refine ⟨L ++ tail,⟨by simp [hn], ?_, ?_, ?_⟩,⟨tail,rfl⟩,by simp [tail]⟩
  · apply List.nodup_append.mpr
    exact ⟨hnd,tailnd,fun a ha b hb e => (tailok b hb).2 (e ▸ ha)⟩
  · apply List.isChain_append.mpr
    refine ⟨hchain,tailc,?_⟩
    intro a ha b hb
    have e : a = x := by simpa [last,eq_comm] using ha
    subst a
    apply vstart
    cases V with
    | nil => contradiction
    | cons v vs => exact hb
  · intro i hi
    by_cases h : i < L.length
    · rw [List.getElem_append_left h]; exact hbounds i h
    · have hh := Nat.le_of_not_gt h
      rw [List.getElem_append_right hh]
      intro p hp hd
      exact ((tailok _ (List.getElem_mem _)).1 p hp hd).trans (mono.monotone hh)

private theorem enough {L : List ℕ} {n : ℕ} (h : ∀ j < n, j ∈ L) : n ≤ L.length := by
  have hs : Finset.range n ⊆ L.toFinset := fun j hj => List.mem_toFinset.mpr (h j (Finset.mem_range.mp hj))
  simpa using (Finset.card_le_card hs).trans L.toFinset_card_le

/-- Extend successively to include each integer, preserving every earlier position. -/
theorem extendAll (L : List ℕ) (hL : Good L) :
    ∃ t : Equiv.Perm ℕ, OMA.S_oeis_a300012.IsPrimeTour t ∧
      OMA.S_oeis_a300012.SatisfiesPrimeBound t ∧ ∀ i (hi : i < L.length), t i = L[i] := by
  classical
  let Stage (n : ℕ) := {B : List ℕ // Good B ∧ ∀ j < n, j ∈ B}
  have forward (n : ℕ) (S : Stage n) : ∃ T : Stage (n+1), S.val <+: T.val := by
    obtain ⟨B,gB,pre,hB⟩ := hit S.property.1 n (enough S.property.2)
    refine ⟨⟨B,gB,?_⟩,pre⟩
    intro j hj
    by_cases e : j=n
    · simpa [e] using hB
    · exact pre.subset (S.property.2 j (by omega))
  let stage (n : ℕ) : Stage n := Nat.rec (motive := Stage)
    (⟨L,hL,by simp⟩ : Stage 0) (fun n S => (forward n S).choose) n
  have step (n : ℕ) : (stage n).val <+: (stage (n+1)).val := (forward n (stage n)).choose_spec
  have pref (n m : ℕ) (h : n ≤ m) : (stage n).val <+: (stage m).val := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ m _ ih => exact ih.trans (step m)
  have size (n : ℕ) : n ≤ (stage n).val.length := enough (stage n).property.2
  let F (i : ℕ) : ℕ := (stage (i+1)).val[i]'(by have := size (i+1); omega)
  have agrees (m i : ℕ) (hi : i < (stage m).val.length) : F i = (stage m).val[i] := by
    by_cases h : i+1 ≤ m
    · exact (pref _ _ h).getElem (by have := size (i+1); omega)
    · exact ((pref _ _ (by omega : m ≤ i+1)).getElem hi).symm
  have inj : Function.Injective F := by
    intro i j h
    let m := max i j + 1
    have hi : i < (stage m).val.length := (Nat.lt_succ_of_le (le_max_left _ _)).trans_le (size m)
    have hj : j < (stage m).val.length := (Nat.lt_succ_of_le (le_max_right _ _)).trans_le (size m)
    exact (stage m).property.1.2.1.getElem_inj_iff.mp ((agrees m i hi).symm.trans (h.trans (agrees m j hj)))
  have surj : Function.Surjective F := by
    intro j
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem ((stage (j+1)).property.2 j (by omega))
    exact ⟨i,(agrees (j+1) i hi).trans he⟩
  refine ⟨Equiv.ofBijective F ⟨inj,surj⟩,?_,?_,?_⟩
  · intro i
    change Adj (F i) (F (i+1))
    have hl := size (i+2)
    rw [agrees (i+2) i (by omega), agrees (i+2) (i+1) (by omega)]
    exact List.isChain_iff_getElem.mp (stage (i+2)).property.1.2.2.1 i (by omega)
  · intro i
    exact (stage (i+1)).property.1.2.2.2 i (by have := size (i+1); omega)
  · intro i hi
    exact agrees 0 i hi
end PrimeTour

theorem OMA.solution : OMA.R_oeis_a300012_R1.H1 := by
  intro L hzero hn hc hb
  exact PrimeTour.extendAll L ⟨by rintro rfl; simp at hzero,hn,hc,hb⟩
