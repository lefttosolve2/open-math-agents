import OMAReductions.R_oeis_a238268_R1

theorem OMA.solution : OMA.R_oeis_a238268_R1.H1 := by
  unfold OMA.R_oeis_a238268_R1.H1
  intro n hn h4
  have hp : ∀ q : ℕ, Nat.Prime q → OMA.S_oeis_a238268.PP q := by
    intro q hq
    unfold OMA.S_oeis_a238268.PP
    exact Or.inl hq
  have h2p : ∀ q : ℕ, Nat.Prime q → OMA.S_oeis_a238268.PP (2 * q) := by
    intro q hq
    unfold OMA.S_oeis_a238268.PP
    exact Or.inr ⟨q, hq, rfl⟩
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p23 : Nat.Prime 23 := by norm_num
  have p29 : Nat.Prime 29 := by norm_num
  have p31 : Nat.Prime 31 := by norm_num
  have p37 : Nat.Prime 37 := by norm_num
  have p41 : Nat.Prime 41 := by norm_num
  have p43 : Nat.Prime 43 := by norm_num
  have p47 : Nat.Prime 47 := by norm_num
  have p53 : Nat.Prime 53 := by norm_num
  have p59 : Nat.Prime 59 := by norm_num
  have p61 : Nat.Prime 61 := by norm_num
  have p67 : Nat.Prime 67 := by norm_num

  have p71 : Nat.Prime 71 := by norm_num
  have p73 : Nat.Prime 73 := by norm_num
  have p79 : Nat.Prime 79 := by norm_num
  have p83 : Nat.Prime 83 := by norm_num
  have p89 : Nat.Prime 89 := by norm_num
  have p97 : Nat.Prime 97 := by norm_num
  have p101 : Nat.Prime 101 := by norm_num
  have p103 : Nat.Prime 103 := by norm_num
  have p107 : Nat.Prime 107 := by norm_num
  have p109 : Nat.Prime 109 := by norm_num
  have p113 : Nat.Prime 113 := by norm_num
  have p127 : Nat.Prime 127 := by norm_num
  have p131 : Nat.Prime 131 := by norm_num
  have p137 : Nat.Prime 137 := by norm_num
  have p139 : Nat.Prime 139 := by norm_num
  have p149 : Nat.Prime 149 := by norm_num
  have p151 : Nat.Prime 151 := by norm_num
  have p157 : Nat.Prime 157 := by norm_num
  have p163 : Nat.Prime 163 := by norm_num
  have p167 : Nat.Prime 167 := by norm_num
  have p173 : Nat.Prime 173 := by norm_num
  have p179 : Nat.Prime 179 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have p191 : Nat.Prime 191 := by norm_num
  have p193 : Nat.Prime 193 := by norm_num
  have p197 : Nat.Prime 197 := by norm_num
  have p199 : Nat.Prime 199 := by norm_num
  have p211 : Nat.Prime 211 := by norm_num
  have p223 : Nat.Prime 223 := by norm_num
  have p227 : Nat.Prime 227 := by norm_num
  have p229 : Nat.Prime 229 := by norm_num
  have p233 : Nat.Prime 233 := by norm_num

  have p239 : Nat.Prime 239 := by norm_num
  have p241 : Nat.Prime 241 := by norm_num
  have p251 : Nat.Prime 251 := by norm_num
  have p257 : Nat.Prime 257 := by norm_num
  have p263 : Nat.Prime 263 := by norm_num
  have p269 : Nat.Prime 269 := by norm_num
  have p271 : Nat.Prime 271 := by norm_num
  have p277 : Nat.Prime 277 := by norm_num
  have p281 : Nat.Prime 281 := by norm_num
  have p283 : Nat.Prime 283 := by norm_num
  have p293 : Nat.Prime 293 := by norm_num
  interval_cases n
  · exact ⟨2, 2, hp _ p2, hp _ p2, rfl⟩
  · exact ⟨2, 3, hp _ p2, hp _ p3, rfl⟩
  · exact ⟨2, 2 * 2, hp _ p2, h2p _ p2, rfl⟩
  · exact ⟨2, 5, hp _ p2, hp _ p5, rfl⟩
  · exact ⟨2, 2 * 3, hp _ p2, h2p _ p3, rfl⟩
  · exact ⟨2, 7, hp _ p2, hp _ p7, rfl⟩
  · exact ⟨3, 7, hp _ p3, hp _ p7, rfl⟩
  · exact ⟨2 * 2, 7, h2p _ p2, hp _ p7, rfl⟩
  · exact ⟨2, 2 * 5, hp _ p2, h2p _ p5, rfl⟩
  · exact ⟨2, 11, hp _ p2, hp _ p11, rfl⟩
  · exact ⟨3, 11, hp _ p3, hp _ p11, rfl⟩
  · exact ⟨2, 13, hp _ p2, hp _ p13, rfl⟩
  · exact ⟨2, 2 * 7, hp _ p2, h2p _ p7, rfl⟩
  · exact ⟨3, 2 * 7, hp _ p3, h2p _ p7, rfl⟩
  · exact ⟨2 * 2, 2 * 7, h2p _ p2, h2p _ p7, rfl⟩
  · exact ⟨2, 17, hp _ p2, hp _ p17, rfl⟩
  · exact ⟨3, 17, hp _ p3, hp _ p17, rfl⟩
  · exact ⟨2, 19, hp _ p2, hp _ p19, rfl⟩
  · exact ⟨3, 19, hp _ p3, hp _ p19, rfl⟩
  · exact ⟨2 * 2, 19, h2p _ p2, hp _ p19, rfl⟩

  · exact ⟨2, 2 * 11, hp _ p2, h2p _ p11, rfl⟩
  · exact ⟨2, 23, hp _ p2, hp _ p23, rfl⟩
  · exact ⟨3, 23, hp _ p3, hp _ p23, rfl⟩
  · exact ⟨2 * 2, 23, h2p _ p2, hp _ p23, rfl⟩
  · exact ⟨2, 2 * 13, hp _ p2, h2p _ p13, rfl⟩
  · exact ⟨3, 2 * 13, hp _ p3, h2p _ p13, rfl⟩
  · exact ⟨2 * 2, 2 * 13, h2p _ p2, h2p _ p13, rfl⟩
  · exact ⟨2, 29, hp _ p2, hp _ p29, rfl⟩
  · exact ⟨3, 29, hp _ p3, hp _ p29, rfl⟩
  · exact ⟨2, 31, hp _ p2, hp _ p31, rfl⟩
  · exact ⟨3, 31, hp _ p3, hp _ p31, rfl⟩
  · exact ⟨2 * 2, 31, h2p _ p2, hp _ p31, rfl⟩
  · exact ⟨2, 2 * 17, hp _ p2, h2p _ p17, rfl⟩
  · exact ⟨3, 2 * 17, hp _ p3, h2p _ p17, rfl⟩
  · exact ⟨2 * 2, 2 * 17, h2p _ p2, h2p _ p17, rfl⟩
  · exact ⟨2, 37, hp _ p2, hp _ p37, rfl⟩
  · exact ⟨2, 2 * 19, hp _ p2, h2p _ p19, rfl⟩
  · exact ⟨3, 2 * 19, hp _ p3, h2p _ p19, rfl⟩
  · exact ⟨2 * 2, 2 * 19, h2p _ p2, h2p _ p19, rfl⟩
  · exact ⟨2, 41, hp _ p2, hp _ p41, rfl⟩
  · exact ⟨3, 41, hp _ p3, hp _ p41, rfl⟩
  · exact ⟨2, 43, hp _ p2, hp _ p43, rfl⟩
  · exact ⟨3, 43, hp _ p3, hp _ p43, rfl⟩
  · exact ⟨2 * 2, 43, h2p _ p2, hp _ p43, rfl⟩
  · exact ⟨2, 2 * 23, hp _ p2, h2p _ p23, rfl⟩
  · exact ⟨2, 47, hp _ p2, hp _ p47, rfl⟩
  · exact ⟨3, 47, hp _ p3, hp _ p47, rfl⟩
  · exact ⟨2 * 2, 47, h2p _ p2, hp _ p47, rfl⟩
  · exact ⟨5, 47, hp _ p5, hp _ p47, rfl⟩
  · exact ⟨2 * 3, 47, h2p _ p3, hp _ p47, rfl⟩
  · exact ⟨7, 47, hp _ p7, hp _ p47, rfl⟩
  · exact ⟨2, 53, hp _ p2, hp _ p53, rfl⟩

  · exact ⟨3, 53, hp _ p3, hp _ p53, rfl⟩
  · exact ⟨2 * 2, 53, h2p _ p2, hp _ p53, rfl⟩
  · exact ⟨5, 53, hp _ p5, hp _ p53, rfl⟩
  · exact ⟨2 * 3, 53, h2p _ p3, hp _ p53, rfl⟩
  · exact ⟨2, 2 * 29, hp _ p2, h2p _ p29, rfl⟩
  · exact ⟨2, 59, hp _ p2, hp _ p59, rfl⟩
  · exact ⟨3, 59, hp _ p3, hp _ p59, rfl⟩
  · exact ⟨2, 61, hp _ p2, hp _ p61, rfl⟩
  · exact ⟨2, 2 * 31, hp _ p2, h2p _ p31, rfl⟩
  · exact ⟨3, 2 * 31, hp _ p3, h2p _ p31, rfl⟩
  · exact ⟨2 * 2, 2 * 31, h2p _ p2, h2p _ p31, rfl⟩
  · exact ⟨5, 2 * 31, hp _ p5, h2p _ p31, rfl⟩
  · exact ⟨2 * 3, 2 * 31, h2p _ p3, h2p _ p31, rfl⟩
  · exact ⟨2, 67, hp _ p2, hp _ p67, rfl⟩
  · exact ⟨3, 67, hp _ p3, hp _ p67, rfl⟩
  · exact ⟨2 * 2, 67, h2p _ p2, hp _ p67, rfl⟩
  · exact ⟨5, 67, hp _ p5, hp _ p67, rfl⟩
  · exact ⟨2, 71, hp _ p2, hp _ p71, rfl⟩
  · exact ⟨3, 71, hp _ p3, hp _ p71, rfl⟩
  · exact ⟨2, 73, hp _ p2, hp _ p73, rfl⟩
  · exact ⟨2, 2 * 37, hp _ p2, h2p _ p37, rfl⟩
  · exact ⟨3, 2 * 37, hp _ p3, h2p _ p37, rfl⟩
  · exact ⟨2 * 2, 2 * 37, h2p _ p2, h2p _ p37, rfl⟩
  · exact ⟨5, 2 * 37, hp _ p5, h2p _ p37, rfl⟩
  · exact ⟨2 * 3, 2 * 37, h2p _ p3, h2p _ p37, rfl⟩
  · exact ⟨2, 79, hp _ p2, hp _ p79, rfl⟩
  · exact ⟨3, 79, hp _ p3, hp _ p79, rfl⟩
  · exact ⟨2 * 2, 79, h2p _ p2, hp _ p79, rfl⟩
  · exact ⟨2, 2 * 41, hp _ p2, h2p _ p41, rfl⟩
  · exact ⟨2, 83, hp _ p2, hp _ p83, rfl⟩
  · exact ⟨3, 83, hp _ p3, hp _ p83, rfl⟩
  · exact ⟨2 * 2, 83, h2p _ p2, hp _ p83, rfl⟩

  · exact ⟨2, 2 * 43, hp _ p2, h2p _ p43, rfl⟩
  · exact ⟨3, 2 * 43, hp _ p3, h2p _ p43, rfl⟩
  · exact ⟨2 * 2, 2 * 43, h2p _ p2, h2p _ p43, rfl⟩
  · exact ⟨2, 89, hp _ p2, hp _ p89, rfl⟩
  · exact ⟨3, 89, hp _ p3, hp _ p89, rfl⟩
  · exact ⟨2 * 2, 89, h2p _ p2, hp _ p89, rfl⟩
  · exact ⟨5, 89, hp _ p5, hp _ p89, rfl⟩
  · exact ⟨2 * 3, 89, h2p _ p3, hp _ p89, rfl⟩
  · exact ⟨2, 2 * 47, hp _ p2, h2p _ p47, rfl⟩
  · exact ⟨3, 2 * 47, hp _ p3, h2p _ p47, rfl⟩
  · exact ⟨2 * 2, 2 * 47, h2p _ p2, h2p _ p47, rfl⟩
  · exact ⟨2, 97, hp _ p2, hp _ p97, rfl⟩
  · exact ⟨3, 97, hp _ p3, hp _ p97, rfl⟩
  · exact ⟨2 * 2, 97, h2p _ p2, hp _ p97, rfl⟩
  · exact ⟨5, 97, hp _ p5, hp _ p97, rfl⟩
  · exact ⟨2, 101, hp _ p2, hp _ p101, rfl⟩
  · exact ⟨3, 101, hp _ p3, hp _ p101, rfl⟩
  · exact ⟨2, 103, hp _ p2, hp _ p103, rfl⟩
  · exact ⟨3, 103, hp _ p3, hp _ p103, rfl⟩
  · exact ⟨2 * 2, 103, h2p _ p2, hp _ p103, rfl⟩
  · exact ⟨2, 2 * 53, hp _ p2, h2p _ p53, rfl⟩
  · exact ⟨2, 107, hp _ p2, hp _ p107, rfl⟩
  · exact ⟨3, 107, hp _ p3, hp _ p107, rfl⟩
  · exact ⟨2, 109, hp _ p2, hp _ p109, rfl⟩
  · exact ⟨3, 109, hp _ p3, hp _ p109, rfl⟩
  · exact ⟨2 * 2, 109, h2p _ p2, hp _ p109, rfl⟩
  · exact ⟨5, 109, hp _ p5, hp _ p109, rfl⟩
  · exact ⟨2, 113, hp _ p2, hp _ p113, rfl⟩
  · exact ⟨3, 113, hp _ p3, hp _ p113, rfl⟩
  · exact ⟨2 * 2, 113, h2p _ p2, hp _ p113, rfl⟩
  · exact ⟨5, 113, hp _ p5, hp _ p113, rfl⟩
  · exact ⟨2 * 3, 113, h2p _ p3, hp _ p113, rfl⟩

  · exact ⟨2, 2 * 59, hp _ p2, h2p _ p59, rfl⟩
  · exact ⟨3, 2 * 59, hp _ p3, h2p _ p59, rfl⟩
  · exact ⟨2 * 2, 2 * 59, h2p _ p2, h2p _ p59, rfl⟩
  · exact ⟨5, 2 * 59, hp _ p5, h2p _ p59, rfl⟩
  · exact ⟨2, 2 * 61, hp _ p2, h2p _ p61, rfl⟩
  · exact ⟨3, 2 * 61, hp _ p3, h2p _ p61, rfl⟩
  · exact ⟨2 * 2, 2 * 61, h2p _ p2, h2p _ p61, rfl⟩
  · exact ⟨5, 2 * 61, hp _ p5, h2p _ p61, rfl⟩
  · exact ⟨2 * 3, 2 * 61, h2p _ p3, h2p _ p61, rfl⟩
  · exact ⟨2, 127, hp _ p2, hp _ p127, rfl⟩
  · exact ⟨3, 127, hp _ p3, hp _ p127, rfl⟩
  · exact ⟨2 * 2, 127, h2p _ p2, hp _ p127, rfl⟩
  · exact ⟨5, 127, hp _ p5, hp _ p127, rfl⟩
  · exact ⟨2, 131, hp _ p2, hp _ p131, rfl⟩
  · exact ⟨3, 131, hp _ p3, hp _ p131, rfl⟩
  · exact ⟨2 * 2, 131, h2p _ p2, hp _ p131, rfl⟩
  · exact ⟨2, 2 * 67, hp _ p2, h2p _ p67, rfl⟩
  · exact ⟨3, 2 * 67, hp _ p3, h2p _ p67, rfl⟩
  · exact ⟨2 * 2, 2 * 67, h2p _ p2, h2p _ p67, rfl⟩
  · exact ⟨2, 137, hp _ p2, hp _ p137, rfl⟩
  · exact ⟨3, 137, hp _ p3, hp _ p137, rfl⟩
  · exact ⟨2, 139, hp _ p2, hp _ p139, rfl⟩
  · exact ⟨3, 139, hp _ p3, hp _ p139, rfl⟩
  · exact ⟨2 * 2, 139, h2p _ p2, hp _ p139, rfl⟩
  · exact ⟨2, 2 * 71, hp _ p2, h2p _ p71, rfl⟩
  · exact ⟨3, 2 * 71, hp _ p3, h2p _ p71, rfl⟩
  · exact ⟨2 * 2, 2 * 71, h2p _ p2, h2p _ p71, rfl⟩
  · exact ⟨5, 2 * 71, hp _ p5, h2p _ p71, rfl⟩
  · exact ⟨2, 2 * 73, hp _ p2, h2p _ p73, rfl⟩
  · exact ⟨3, 2 * 73, hp _ p3, h2p _ p73, rfl⟩
  · exact ⟨2 * 2, 2 * 73, h2p _ p2, h2p _ p73, rfl⟩
  · exact ⟨2, 149, hp _ p2, hp _ p149, rfl⟩

  · exact ⟨3, 149, hp _ p3, hp _ p149, rfl⟩
  · exact ⟨2, 151, hp _ p2, hp _ p151, rfl⟩
  · exact ⟨3, 151, hp _ p3, hp _ p151, rfl⟩
  · exact ⟨2 * 2, 151, h2p _ p2, hp _ p151, rfl⟩
  · exact ⟨5, 151, hp _ p5, hp _ p151, rfl⟩
  · exact ⟨2 * 3, 151, h2p _ p3, hp _ p151, rfl⟩
  · exact ⟨7, 151, hp _ p7, hp _ p151, rfl⟩
  · exact ⟨2, 157, hp _ p2, hp _ p157, rfl⟩
  · exact ⟨2, 2 * 79, hp _ p2, h2p _ p79, rfl⟩
  · exact ⟨3, 2 * 79, hp _ p3, h2p _ p79, rfl⟩
  · exact ⟨2 * 2, 2 * 79, h2p _ p2, h2p _ p79, rfl⟩
  · exact ⟨5, 2 * 79, hp _ p5, h2p _ p79, rfl⟩
  · exact ⟨2 * 3, 2 * 79, h2p _ p3, h2p _ p79, rfl⟩
  · exact ⟨2, 163, hp _ p2, hp _ p163, rfl⟩
  · exact ⟨3, 163, hp _ p3, hp _ p163, rfl⟩
  · exact ⟨2 * 2, 163, h2p _ p2, hp _ p163, rfl⟩
  · exact ⟨2, 2 * 83, hp _ p2, h2p _ p83, rfl⟩
  · exact ⟨2, 167, hp _ p2, hp _ p167, rfl⟩
  · exact ⟨3, 167, hp _ p3, hp _ p167, rfl⟩
  · exact ⟨2 * 2, 167, h2p _ p2, hp _ p167, rfl⟩
  · exact ⟨5, 167, hp _ p5, hp _ p167, rfl⟩
  · exact ⟨2 * 3, 167, h2p _ p3, hp _ p167, rfl⟩
  · exact ⟨7, 167, hp _ p7, hp _ p167, rfl⟩
  · exact ⟨2, 173, hp _ p2, hp _ p173, rfl⟩
  · exact ⟨3, 173, hp _ p3, hp _ p173, rfl⟩
  · exact ⟨2 * 2, 173, h2p _ p2, hp _ p173, rfl⟩
  · exact ⟨5, 173, hp _ p5, hp _ p173, rfl⟩
  · exact ⟨2 * 3, 173, h2p _ p3, hp _ p173, rfl⟩
  · exact ⟨2, 2 * 89, hp _ p2, h2p _ p89, rfl⟩
  · exact ⟨2, 179, hp _ p2, hp _ p179, rfl⟩
  · exact ⟨3, 179, hp _ p3, hp _ p179, rfl⟩
  · exact ⟨2, 181, hp _ p2, hp _ p181, rfl⟩

  · exact ⟨3, 181, hp _ p3, hp _ p181, rfl⟩
  · exact ⟨2 * 2, 181, h2p _ p2, hp _ p181, rfl⟩
  · exact ⟨5, 181, hp _ p5, hp _ p181, rfl⟩
  · exact ⟨2 * 3, 181, h2p _ p3, hp _ p181, rfl⟩
  · exact ⟨7, 181, hp _ p7, hp _ p181, rfl⟩
  · exact ⟨2 * 5, 179, h2p _ p5, hp _ p179, rfl⟩
  · exact ⟨11, 179, hp _ p11, hp _ p179, rfl⟩
  · exact ⟨2 * 5, 181, h2p _ p5, hp _ p181, rfl⟩
  · exact ⟨11, 181, hp _ p11, hp _ p181, rfl⟩
  · exact ⟨2, 191, hp _ p2, hp _ p191, rfl⟩
  · exact ⟨3, 191, hp _ p3, hp _ p191, rfl⟩
  · exact ⟨2, 193, hp _ p2, hp _ p193, rfl⟩
  · exact ⟨2, 2 * 97, hp _ p2, h2p _ p97, rfl⟩
  · exact ⟨3, 2 * 97, hp _ p3, h2p _ p97, rfl⟩
  · exact ⟨2 * 2, 2 * 97, h2p _ p2, h2p _ p97, rfl⟩
  · exact ⟨2, 197, hp _ p2, hp _ p197, rfl⟩
  · exact ⟨3, 197, hp _ p3, hp _ p197, rfl⟩
  · exact ⟨2, 199, hp _ p2, hp _ p199, rfl⟩
  · exact ⟨3, 199, hp _ p3, hp _ p199, rfl⟩
  · exact ⟨2 * 2, 199, h2p _ p2, hp _ p199, rfl⟩
  · exact ⟨2, 2 * 101, hp _ p2, h2p _ p101, rfl⟩
  · exact ⟨3, 2 * 101, hp _ p3, h2p _ p101, rfl⟩
  · exact ⟨2 * 2, 2 * 101, h2p _ p2, h2p _ p101, rfl⟩
  · exact ⟨5, 2 * 101, hp _ p5, h2p _ p101, rfl⟩
  · exact ⟨2, 2 * 103, hp _ p2, h2p _ p103, rfl⟩
  · exact ⟨3, 2 * 103, hp _ p3, h2p _ p103, rfl⟩
  · exact ⟨2 * 2, 2 * 103, h2p _ p2, h2p _ p103, rfl⟩
  · exact ⟨5, 2 * 103, hp _ p5, h2p _ p103, rfl⟩
  · exact ⟨2 * 3, 2 * 103, h2p _ p3, h2p _ p103, rfl⟩
  · exact ⟨2, 211, hp _ p2, hp _ p211, rfl⟩
  · exact ⟨3, 211, hp _ p3, hp _ p211, rfl⟩
  · exact ⟨2 * 2, 211, h2p _ p2, hp _ p211, rfl⟩

  · exact ⟨2, 2 * 107, hp _ p2, h2p _ p107, rfl⟩
  · exact ⟨3, 2 * 107, hp _ p3, h2p _ p107, rfl⟩
  · exact ⟨2 * 2, 2 * 107, h2p _ p2, h2p _ p107, rfl⟩
  · exact ⟨5, 2 * 107, hp _ p5, h2p _ p107, rfl⟩
  · exact ⟨2, 2 * 109, hp _ p2, h2p _ p109, rfl⟩
  · exact ⟨3, 2 * 109, hp _ p3, h2p _ p109, rfl⟩
  · exact ⟨2 * 2, 2 * 109, h2p _ p2, h2p _ p109, rfl⟩
  · exact ⟨5, 2 * 109, hp _ p5, h2p _ p109, rfl⟩
  · exact ⟨2 * 3, 2 * 109, h2p _ p3, h2p _ p109, rfl⟩
  · exact ⟨2, 223, hp _ p2, hp _ p223, rfl⟩
  · exact ⟨3, 223, hp _ p3, hp _ p223, rfl⟩
  · exact ⟨2 * 2, 223, h2p _ p2, hp _ p223, rfl⟩
  · exact ⟨2, 2 * 113, hp _ p2, h2p _ p113, rfl⟩
  · exact ⟨2, 227, hp _ p2, hp _ p227, rfl⟩
  · exact ⟨3, 227, hp _ p3, hp _ p227, rfl⟩
  · exact ⟨2, 229, hp _ p2, hp _ p229, rfl⟩
  · exact ⟨3, 229, hp _ p3, hp _ p229, rfl⟩
  · exact ⟨2 * 2, 229, h2p _ p2, hp _ p229, rfl⟩
  · exact ⟨5, 229, hp _ p5, hp _ p229, rfl⟩
  · exact ⟨2, 233, hp _ p2, hp _ p233, rfl⟩
  · exact ⟨3, 233, hp _ p3, hp _ p233, rfl⟩
  · exact ⟨2 * 2, 233, h2p _ p2, hp _ p233, rfl⟩
  · exact ⟨5, 233, hp _ p5, hp _ p233, rfl⟩
  · exact ⟨2 * 3, 233, h2p _ p3, hp _ p233, rfl⟩
  · exact ⟨7, 233, hp _ p7, hp _ p233, rfl⟩
  · exact ⟨2, 239, hp _ p2, hp _ p239, rfl⟩
  · exact ⟨3, 239, hp _ p3, hp _ p239, rfl⟩
  · exact ⟨2, 241, hp _ p2, hp _ p241, rfl⟩
  · exact ⟨3, 241, hp _ p3, hp _ p241, rfl⟩
  · exact ⟨2 * 2, 241, h2p _ p2, hp _ p241, rfl⟩
  · exact ⟨5, 241, hp _ p5, hp _ p241, rfl⟩
  · exact ⟨2 * 3, 241, h2p _ p3, hp _ p241, rfl⟩

  · exact ⟨7, 241, hp _ p7, hp _ p241, rfl⟩
  · exact ⟨2 * 5, 239, h2p _ p5, hp _ p239, rfl⟩
  · exact ⟨11, 239, hp _ p11, hp _ p239, rfl⟩
  · exact ⟨2 * 5, 241, h2p _ p5, hp _ p241, rfl⟩
  · exact ⟨11, 241, hp _ p11, hp _ p241, rfl⟩
  · exact ⟨2, 251, hp _ p2, hp _ p251, rfl⟩
  · exact ⟨3, 251, hp _ p3, hp _ p251, rfl⟩
  · exact ⟨2 * 2, 251, h2p _ p2, hp _ p251, rfl⟩
  · exact ⟨2, 2 * 127, hp _ p2, h2p _ p127, rfl⟩
  · exact ⟨3, 2 * 127, hp _ p3, h2p _ p127, rfl⟩
  · exact ⟨2 * 2, 2 * 127, h2p _ p2, h2p _ p127, rfl⟩
  · exact ⟨2, 257, hp _ p2, hp _ p257, rfl⟩
  · exact ⟨3, 257, hp _ p3, hp _ p257, rfl⟩
  · exact ⟨2 * 2, 257, h2p _ p2, hp _ p257, rfl⟩
  · exact ⟨5, 257, hp _ p5, hp _ p257, rfl⟩
  · exact ⟨2 * 3, 257, h2p _ p3, hp _ p257, rfl⟩
  · exact ⟨2, 2 * 131, hp _ p2, h2p _ p131, rfl⟩
  · exact ⟨2, 263, hp _ p2, hp _ p263, rfl⟩
  · exact ⟨3, 263, hp _ p3, hp _ p263, rfl⟩
  · exact ⟨2 * 2, 263, h2p _ p2, hp _ p263, rfl⟩
  · exact ⟨5, 263, hp _ p5, hp _ p263, rfl⟩
  · exact ⟨2 * 3, 263, h2p _ p3, hp _ p263, rfl⟩
  · exact ⟨7, 263, hp _ p7, hp _ p263, rfl⟩
  · exact ⟨2, 269, hp _ p2, hp _ p269, rfl⟩
  · exact ⟨3, 269, hp _ p3, hp _ p269, rfl⟩
  · exact ⟨2, 271, hp _ p2, hp _ p271, rfl⟩
  · exact ⟨3, 271, hp _ p3, hp _ p271, rfl⟩
  · exact ⟨2 * 2, 271, h2p _ p2, hp _ p271, rfl⟩
  · exact ⟨2, 2 * 137, hp _ p2, h2p _ p137, rfl⟩
  · exact ⟨3, 2 * 137, hp _ p3, h2p _ p137, rfl⟩
  · exact ⟨2 * 2, 2 * 137, h2p _ p2, h2p _ p137, rfl⟩
  · exact ⟨2, 277, hp _ p2, hp _ p277, rfl⟩

  · exact ⟨2, 2 * 139, hp _ p2, h2p _ p139, rfl⟩
  · exact ⟨3, 2 * 139, hp _ p3, h2p _ p139, rfl⟩
  · exact ⟨2 * 2, 2 * 139, h2p _ p2, h2p _ p139, rfl⟩
  · exact ⟨2, 281, hp _ p2, hp _ p281, rfl⟩
  · exact ⟨3, 281, hp _ p3, hp _ p281, rfl⟩
  · exact ⟨2, 283, hp _ p2, hp _ p283, rfl⟩
  · exact ⟨3, 283, hp _ p3, hp _ p283, rfl⟩
  · exact ⟨2 * 2, 283, h2p _ p2, hp _ p283, rfl⟩
  · exact ⟨5, 283, hp _ p5, hp _ p283, rfl⟩
  · exact ⟨2 * 3, 283, h2p _ p3, hp _ p283, rfl⟩
  · exact ⟨7, 283, hp _ p7, hp _ p283, rfl⟩
  · exact ⟨2 * 5, 281, h2p _ p5, hp _ p281, rfl⟩
  · exact ⟨11, 281, hp _ p11, hp _ p281, rfl⟩
  · exact ⟨2 * 5, 283, h2p _ p5, hp _ p283, rfl⟩
  · exact ⟨11, 283, hp _ p11, hp _ p283, rfl⟩
  · exact ⟨2, 293, hp _ p2, hp _ p293, rfl⟩
  · exact ⟨3, 293, hp _ p3, hp _ p293, rfl⟩
  · exact ⟨2 * 2, 293, h2p _ p2, hp _ p293, rfl⟩
  · exact ⟨5, 293, hp _ p5, hp _ p293, rfl⟩
  · exact ⟨2 * 3, 293, h2p _ p3, hp _ p293, rfl⟩
  · exact ⟨2, 2 * 149, hp _ p2, h2p _ p149, rfl⟩

