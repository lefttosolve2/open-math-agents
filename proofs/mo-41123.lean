import OMAStatements.S_mo_41123

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι inst E hn hc hi
  classical
  obtain ⟨o⟩ := hn
  obtain ⟨a,b,hab,ho⟩ := Finset.card_eq_two.mp (hc o)
  by_cases ha : ∀ i, a ∈ E i
  · exact Or.inl ⟨a,ha⟩
  by_cases hb : ∀ i, b ∈ E i
  · exact Or.inl ⟨b,hb⟩
  push_neg at ha hb
  obtain ⟨i,hi'⟩ := ha
  obtain ⟨j,hj'⟩ := hb
  have meet (k l : ι) : ∃ x, x ∈ E k ∧ x ∈ E l := by
    obtain ⟨x,hx⟩ := hi k l
    exact ⟨x,Finset.mem_inter.mp hx⟩
  obtain ⟨v,hv,hvi⟩ := meet o i
  obtain ⟨w,hw,hwj⟩ := meet o j
  obtain ⟨c,hci,hcj⟩ := meet i j
  refine Or.inr ⟨a,b,c,?_⟩
  intro k x hx
  obtain ⟨p,q,_,h1⟩ := Finset.card_eq_two.mp (hc i)
  obtain ⟨r,s,_,h2⟩ := Finset.card_eq_two.mp (hc j)
  obtain ⟨t,u,_,h3⟩ := Finset.card_eq_two.mp (hc k)
  obtain ⟨d,hd,hdk⟩ := meet o k
  obtain ⟨e,he,hek⟩ := meet i k
  obtain ⟨f,hf,hfk⟩ := meet j k
  simp only [ho,h1,h2,h3,Finset.mem_insert,Finset.mem_singleton] at hv hvi hw hwj hci hcj hi' hj' hx hd hdk he hek hf hfk ⊢
  grind only
