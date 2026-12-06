import OMAStatements.S_arxiv_2511_02760

open Set OMA.S_arxiv_2511_02760

namespace OMA.X_arxiv_2511_02760

private theorem stays {V E : Type*} {r s : E → V} {H : Set V}
    (hH : ∀ a, r a ∈ H → s a ∈ H)
    {n : Option ℕ} {v : ℕ → V} {e : ℕ → Option E} {j : ℕ}
    (hp : PathIn r s univ n v e) (hj : v j ∈ H) :
    ∀ i, Within n (j+i) → v (j+i) ∈ H := by
  intro i
  induction i with
  | zero => exact fun _ => by simpa
  | succ i ih =>
    intro hi
    have hi' : Within n (j+i+1) := by simpa [Nat.add_assoc] using hi
    have hprev : Within n (j+i) := fun m hm => (Nat.le_succ _).trans (hi' m hm)
    obtain ⟨a,_,hr,hs⟩ := hp.2 (j+i) hi'
    have hh : r a ∈ H := hr ▸ ih hprev
    rw [Nat.add_succ, ← hs]
    exact hH a hh

private theorem suffix_iff (n : Option ℕ) (j i : ℕ) (hj : Within n j) :
    Within (n.map (· - j)) i ↔ Within n (j+i) := by
  cases n with
  | none => simp [Within]
  | some m =>
    have h := hj m rfl
    simp only [Option.map_some, Within, Option.some.injEq, forall_eq']
    omega

private theorem restrict_path {V E : Type*} {r s : E → V} {H : Set V}
    {n : Option ℕ} {v : ℕ → V} {e : ℕ → Option E} (h : PathIn r s H n v e) :
    PathIn r s univ n v e := ⟨fun _ _ => mem_univ _,h.2⟩

end OMA.X_arxiv_2511_02760

open OMA.X_arxiv_2511_02760

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  intro V E r s H hH hsat
  classical
  constructor
  · intro h
    constructor
    · intro n v e hp hinj hlast
      have hterminal : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (univ : Set V) := by
        intro m hm a ha _
        exact hlast m hm a ha (hH a (ha ▸ hp.1 m (by simp [Within,hm])))
      obtain ⟨m,w,f,hw,hstart,hend,hd⟩ := h n v e (restrict_path hp) hinj hterminal
      obtain ⟨i,hi,heq⟩ := hstart
      have hstart' : w 0 ∈ H := heq ▸ hp.1 i hi
      exact ⟨m,w,f,⟨fun j hj => by simpa using stays hH hw hstart' j (by simpa using hj),hw.2⟩,
        ⟨i,hi,heq⟩,hend,hd⟩
    · intro n v e hp hinj hlast
      have hterminal : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (univ : Set V) := by
        intro m hm a ha _
        have hv : v m ∉ H := hp.1 m (by simp [Within,hm])
        exact hv (hsat _ ⟨a,ha⟩ (fun b hb => by simpa using hlast m hm b hb))
      obtain ⟨m,w,f,hw,hstart,hend,hd⟩ := h n v e (restrict_path hp) hinj hterminal
      obtain ⟨i,hi,heq⟩ := hend
      have hfinal : w m ∉ H := heq ▸ hp.1 i hi
      refine ⟨m,w,f,⟨?_,hw.2⟩,hstart,⟨i,hi,heq⟩,hd⟩
      intro j hj hjH
      have hj' : j ≤ m := hj m rfl
      have hs := stays hH hw hjH (m-j) (by simp [Within]; omega)
      exact hfinal (by simpa [Nat.add_sub_of_le hj'] using hs)
  · rintro ⟨h,hc⟩ n v e hp hinj hlast
    by_cases hex : ∃ j, Within n j ∧ v j ∈ H
    · let j := Nat.find hex
      have hj : Within n j ∧ v j ∈ H := Nat.find_spec hex
      let n' := n.map (· - j)
      let v' (i : ℕ) := v (j+i)
      let e' (i : ℕ) := e (j+i)
      have hn' (i : ℕ) : Within n' i ↔ Within n (j+i) := suffix_iff n j i hj.1
      have hp' : PathIn r s H n' v' e' := by
        refine ⟨fun i hi => stays hH hp hj.2 i ((hn' i).mp hi),?_⟩
        intro i hi
        exact hp.2 (j+i) (by simpa [Nat.add_assoc] using (hn' _).mp hi)
      have hi' : InjOn v' {i | Within n' i} := by
        intro i hi k hk he
        have hh := hinj ((hn' i).mp hi) ((hn' k).mp hk) he
        omega
      have hl' : ∀ m, n' = some m → ∀ a, r a = v' m → s a ∉ H := by
        intro m hm a ha _
        cases hnm : n with
        | none => simp [n',hnm] at hm
        | some b =>
          have hbj := hj.1 b hnm
          have hbm : b-j=m := by simpa [n',hnm] using hm
          have hEq : j+m=b := by omega
          exact hlast b hnm a (by simpa [v',hEq] using ha) (mem_univ _)
      obtain ⟨m,w,f,hw,⟨i,hi,hiw⟩,⟨k,hk,hkw⟩,l,hl,hne⟩ := h n' v' e' hp' hi' hl'
      refine ⟨m,w,f,restrict_path hw,⟨j+i,(hn' _).mp hi,hiw⟩,⟨j+k,(hn' _).mp hk,hkw⟩,l,hl,?_⟩
      intro b hb
      by_cases hbj : b < j
      · intro he
        have hbl : Within n b := fun z hz => (Nat.le_succ _).trans (hb z hz)
        have hout : v b ∉ H := fun hh => Nat.find_min' hex ⟨hbl,hh⟩ |>.not_gt hbj
        obtain ⟨a,hea,hra,_⟩ := hp.2 b hb
        obtain ⟨a',hea',hra',_⟩ := hw.2 l (by simp [Within]; omega)
        have heq : a = a' := Option.some.inj (hea.symm.trans (he.symm.trans hea'))
        subst a'
        have hwH := hw.1 l (by simp [Within]; omega)
        exact hout (hra ▸ (hra'.symm ▸ hwH))
      · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hbj)
        exact hne c ((hn' (c+1)).mpr (by simpa [Nat.add_assoc] using hb))
    · have hp' : PathIn r s Hᶜ n v e :=
        ⟨fun j hj hV => hex ⟨j,hj,hV⟩,hp.2⟩
      obtain ⟨m,w,f,hw,hs,he,hd⟩ := hc n v e hp' hinj
        (fun z hz a ha _ => hlast z hz a ha (mem_univ _))
      exact ⟨m,w,f,restrict_path hw,hs,he,hd⟩
