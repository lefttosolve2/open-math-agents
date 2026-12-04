import OMAReductions.R_oeis_a220091_R1

theorem OMA.solution : OMA.R_oeis_a220091_R1.H1 := by
  unfold OMA.R_oeis_a220091_R1.H1
  intro n hn hcond
  -- the odd branch is vacuous: Odd n ∧ 18680 ≤ n contradicts n ≤ 8270
  have hev : Even n ∧ 8070 ≤ n := by
    rcases hcond with h | ⟨_, h⟩
    exact h
    omega
  clear hcond
  -- write n = k + k, so the case split has only the 101 even values
  obtain ⟨⟨k, rfl⟩, hlo⟩ := hev
  have hk1 : 4035 ≤ k := by omega
  have hk2 : k ≤ 4135 := by omega
  clear hn hlo
  interval_cases k
  -- n = 8070
  exact ⟨8053, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8072
  exact ⟨8069, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8074
  exact ⟨8069, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8076
  exact ⟨8069, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8078
  exact ⟨7681, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8080
  exact ⟨7487, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8082
  exact ⟨8059, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8084
  exact ⟨8081, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8086
  exact ⟨8081, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8088
  exact ⟨8081, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8090
  exact ⟨8087, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8092
  exact ⟨8089, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8094
  exact ⟨8089, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8096
  exact ⟨8093, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8098
  exact ⟨8093, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8100
  exact ⟨8093, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8102
  exact ⟨7789, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8104
  exact ⟨8101, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8106
  exact ⟨8101, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8108
  exact ⟨8101, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8110
  exact ⟨8093, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8112
  exact ⟨8089, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8114
  exact ⟨8111, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8116
  exact ⟨8111, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8118
  exact ⟨8111, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8120
  exact ⟨8117, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8122
  exact ⟨8117, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8124
  exact ⟨8117, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8126
  exact ⟨8123, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8128
  exact ⟨8123, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8130
  exact ⟨8123, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8132
  exact ⟨7759, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8134
  exact ⟨8117, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8136
  exact ⟨8089, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8138
  exact ⟨7741, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8140
  exact ⟨8123, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8142
  exact ⟨8039, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8144
  exact ⟨7237, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8146
  exact ⟨8123, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8148
  exact ⟨8101, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8150
  exact ⟨8147, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8152
  exact ⟨8147, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8154
  exact ⟨8147, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8156
  exact ⟨8053, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8158
  exact ⟨8111, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8160
  exact ⟨8053, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8162
  exact ⟨8059, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8164
  exact ⟨8161, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8166
  exact ⟨8161, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8168
  exact ⟨8161, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8170
  exact ⟨8167, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8172
  exact ⟨8167, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8174
  exact ⟨8171, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8176
  exact ⟨8171, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8178
  exact ⟨8171, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8180
  exact ⟨7867, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8182
  exact ⟨8179, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8184
  exact ⟨8179, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8186
  exact ⟨8179, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8188
  exact ⟨8171, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8190
  exact ⟨8167, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8192
  exact ⟨8089, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8194
  exact ⟨8191, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8196
  exact ⟨8191, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8198
  exact ⟨8191, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8200
  exact ⟨8093, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8202
  exact ⟨8179, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8204
  exact ⟨8101, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8206
  exact ⟨8069, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8208
  exact ⟨8191, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8210
  exact ⟨7927, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8212
  exact ⟨8209, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8214
  exact ⟨8209, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8216
  exact ⟨8209, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8218
  exact ⟨8171, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8220
  exact ⟨8117, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8222
  exact ⟨8219, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8224
  exact ⟨8221, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8226
  exact ⟨8221, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8228
  exact ⟨8221, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8230
  exact ⟨8123, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8232
  exact ⟨8209, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8234
  exact ⟨8231, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8236
  exact ⟨8233, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8238
  exact ⟨8233, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8240
  exact ⟨8237, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8242
  exact ⟨8237, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8244
  exact ⟨8237, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8246
  exact ⟨8243, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8248
  exact ⟨8243, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8250
  exact ⟨8243, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8252
  exact ⟨7879, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8254
  exact ⟨8237, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8256
  exact ⟨8233, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8258
  exact ⟨7681, 577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8260
  exact ⟨8243, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8262
  exact ⟨7949, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8264
  exact ⟨8161, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8266
  exact ⟨8263, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8268
  exact ⟨8263, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- n = 8270
  exact ⟨8263, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
