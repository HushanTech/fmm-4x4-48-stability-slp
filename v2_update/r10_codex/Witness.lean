import Init
namespace R10
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
structure Mat where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c13 : Int
  c14 : Int
  c15 : Int
  c16 : Int
  c17 : Int
  c18 : Int
  c19 : Int
  c20 : Int
  c21 : Int
  c22 : Int
  c23 : Int
  c24 : Int

def circuit (a b : Nat → Int) : Mat :=
  let x50 := a 0 - a 1
  let x51 := a 14 - a 22
  let x52 := a 22 + a 24
  let x53 := a 22 - a 10
  let x54 := a 13 - a 8
  let x55 := a 15 + a 17
  let x56 := a 12 + a 22
  let x57 := a 10 + a 12
  let x58 := a 24 - a 23
  let x59 := a 20 + a 22
  let x60 := a 10 - a 11
  let x61 := a 14 - x54
  let x62 := a 1 + a 16
  let x63 := a 17 + a 19
  let x64 := a 15 - a 19
  let x65 := x58 + x61
  let x66 := x61 - a 8
  let x67 := a 11 + x53
  let x68 := x50 - a 4
  let x69 := a 23 + x54
  let x70 := a 16 - x64
  let x71 := x62 - a 11
  let x72 := a 2 + a 17
  let x73 := x57 - a 2
  let x74 := x60 - a 14
  let x75 := x71 - a 21
  let x76 := x59 - a 21
  let x77 := a 9 - x65
  let x78 := a 0 - x73
  let x79 := x55 + x78
  let x80 := a 7 + x77
  let x81 := x58 + x80
  let x82 := a 11 - x73
  let x83 := a 17 - x73
  let x84 := x74 - x68
  let x85 := a 11 + x83
  let x86 := a 21 - x79
  let x87 := a 16 + x84
  let x88 := x77 - a 5
  let x89 := x79 - x59
  let x90 := x74 + x85
  let x91 := x58 + x88
  let x92 := x87 - x55
  let x93 := a 6 + x91
  let x94 := x52 - x92
  let x95 := a 6 + x88
  let x96 := x66 + x93
  let x97 := a 6 - x96
  let x98 := x76 - x94
  let x99 := x55 + x98
  let x100 := x63 + x98
  let x101 := x68 + x96
  let x102 := a 3 + x101
  let x103 := a 18 + x102
  let x104 := a 8 + x101
  let x105 := x102 - x50
  let x106 := x99 - a 16
  let x107 := a 13 + x101
  let x108 := x104 - x103
  let x109 := a 6 - x105
  let x110 := a 23 + x107
  let x111 := x102 - x110
  let x112 := x109 - a 0
  let x113 := a 3 + x112
  let x114 := x109 - a 5
  let x115 := a 13 - x113
  let x116 := a 23 + x115
  let x117 := a 7 - x114
  let x118 := x112 - a 18
  let x119 := a 18 - x114
  let x120 := x111 + x114
  let x121 := a 2 - x117
  let x122 := x119 - a 19
  let x123 := a 18 - x121
  let x124 := x111 + x121
  let x125 := a 5 - x122
  let x126 := a 7 + x122
  let x127 := x122 - a 9
  let x128 := a 23 + x124
  let x129 := x125 - a 6
  let x130 := b 10 + b 12
  let x131 := b 4 + b 24
  let x132 := b 9 - b 24
  let x133 := b 3 - b 13
  let x134 := b 0 + b 12
  let x135 := b 18 + b 23
  let x136 := b 1 + b 21
  let x137 := b 19 - x132
  let x138 := b 21 + x132
  let x139 := b 0 + b 20
  let x140 := b 9 - b 5
  let x141 := b 12 - b 2
  let x142 := b 16 + b 21
  let x143 := b 10 - x139
  let x144 := b 23 + x133
  let x145 := b 5 - x138
  let x146 := b 2 + b 7
  let x147 := b 5 + x134
  let x148 := b 11 + b 13
  let x149 := b 0 + b 5
  let x150 := x140 - b 0
  let x151 := x137 - x142
  let x152 := b 6 - x138
  let x153 := b 15 + x139
  let x154 := b 12 + x139
  let x155 := b 9 + x151
  let x156 := x141 - b 22
  let x157 := x150 - x146
  let x158 := b 7 + x145
  let x159 := x137 + x149
  let x160 := b 8 + x152
  let x161 := x158 - x160
  let x162 := b 7 - x140
  let x163 := x136 + x152
  let x164 := x155 + x162
  let x165 := b 12 + x153
  let x166 := b 11 - x143
  let x167 := b 6 + x151
  let x168 := b 15 + x166
  let x169 := b 13 + x166
  let x170 := b 19 + x163
  let x171 := x157 - b 9
  let x172 := x171 - x137
  let x173 := b 5 + x151
  let x174 := b 19 - x159
  let x175 := x166 - x136
  let x176 := b 17 - x156
  let x177 := x165 - x142
  let x178 := b 4 + x157
  let x179 := b 19 + x172
  let x180 := b 8 + x167
  let x181 := x131 - x163
  let x182 := b 20 - x169
  let x183 := b 13 + x168
  let x184 := x180 - x155
  let x185 := x175 - x144
  let x186 := x181 - b 8
  let x187 := x161 - x186
  let x188 := b 14 - x178
  let x189 := x177 - x134
  let x190 := b 14 - x181
  let x191 := x186 - b 3
  let x192 := x156 - x185
  let x193 := x131 - x191
  let x194 := b 14 - x191
  let x195 := x185 - b 17
  let x196 := x190 - b 11
  let x197 := x189 - b 18
  let x198 := b 17 + x197
  let x199 := x197 - x144
  let x200 := b 4 - x191
  let x201 := x188 - x146
  let x202 := x198 - b 20
  let x203 := b 19 + x193
  let x204 := b 22 + x198
  let x205 := b 23 - x204
  let x206 := x133 + x205
  let x207 := b 8 + x196
  let x208 := b 18 + x204
  let x209 := b 21 + x202
  let x210 := x161 + x207
  let x211 := x210 - b 7
  let x212 := x192 - x209
  let p0 := x80 * x154
  let p1 := x91 * x174
  let p2 := x53 * x188
  let p3 := x83 * x194
  let p4 := x124 * x165
  let p5 := x93 * x145
  let p6 := x88 * x179
  let p7 := x103 * x180
  let p8 := a 12 * b 10
  let p9 := x78 * x181
  let p10 := x114 * x175
  let p11 := x68 * b 9
  let p12 := x52 * x205
  let p13 := x110 * x164
  let p14 := x129 * x160
  let p15 := x118 * x203
  let p16 := x126 * x169
  let p17 := x115 * x159
  let p18 := x67 * x210
  let p19 := x99 * x157
  let p20 := x65 * x204
  let p21 := x109 * x163
  let p22 := x72 * x148
  let p23 := x128 * x153
  let p24 := x60 * x211
  let p25 := x112 * x170
  let p26 := x106 * x162
  let p27 := x127 * b 23
  let p28 := x61 * x197
  let p29 := x73 * x190
  let p30 := x98 * x134
  let p31 := x66 * x209
  let p32 := x89 * b 3
  let p33 := a 18 * x209
  let p34 := x57 * b 14
  let p35 := x116 * x172
  let p36 := x95 * x158
  let p37 := x125 * x193
  let p38 := a 7 * b 14
  let p39 := x75 * x147
  let p40 := x66 * b 17
  let p41 := x79 * x191
  let p42 := x120 * x176
  let p43 := x96 * x138
  let p44 := x119 * x195
  let p45 := x101 * x151
  let p46 := x86 * x186
  let p47 := x54 * x189
  let p48 := x82 * x196
  let p49 := x63 * x182
  let p50 := x100 * x141
  let p51 := a 8 * x142
  let p52 := x92 * b 0
  let p53 := a 14 * x199
  let p54 := x89 * b 12
  let p55 := a 22 * x212
  let p56 := a 16 * b 9
  let p57 := x97 * x132
  let p58 := x59 * x178
  let p59 := x77 * x156
  let p60 := x75 * x171
  let p61 := x58 * x209
  let p62 := a 7 * x143
  let p63 := x107 * x173
  let p64 := x85 * x207
  let p65 := x123 * x183
  let p66 := x104 * x155
  let p67 := x71 * x149
  let p68 := x87 * x150
  let p69 := a 8 * b 18
  let p70 := a 21 * x181
  let p71 := a 19 * x192
  let p72 := x56 * x130
  let p73 := x81 * x139
  let p74 := a 10 * x201
  let p75 := x64 * x200
  let p76 := x69 * x208
  let p77 := x105 * x152
  let p78 := x102 * x167
  let p79 := x70 * x184
  let p80 := x108 * x135
  let p81 := x113 * x137
  let p82 := x76 * x187
  let p83 := x122 * x185
  let p84 := x75 * b 8
  let p85 := x114 * b 17
  let p86 := a 5 * x131
  let p87 := x90 * x133
  let p88 := x121 * x168
  let p89 := x84 * x140
  let p90 := a 2 * b 11
  let p91 := x51 * x206
  let p92 := x117 * x166
  let x306 := p81 + p56
  let x307 := x306 + p57
  let x308 := p45 + x307
  let x309 := p43 + x308
  let x310 := p69 + x309
  let x311 := x310 - p31
  let x312 := p28 + p47
  let x313 := x312 + x311
  let x314 := p89 - p68
  let x315 := p40 + x313
  let x316 := p63 - p5
  let x317 := x309 + p90
  let x318 := p17 + p1
  let x319 := x318 - x316
  let x320 := p19 + p26
  let x321 := p36 - p13
  let x322 := p20 + x311
  let x323 := x322 + p76
  let x324 := x314 - p67
  let x325 := x324 + x319
  let x326 := x325 - p74
  let x327 := p24 + x326
  let x328 := p77 + x317
  let x329 := p73 + x315
  let x330 := x321 - p61
  let x331 := x330 + x323
  let x332 := p52 - x314
  let x333 := x332 - p30
  let x334 := p23 + x319
  let x335 := x334 + x329
  let x336 := p46 - p70
  let x337 := x336 + p41
  let x338 := p21 + x328
  let x339 := p8 + x315
  let x340 := x339 + x325
  let x341 := p48 + x317
  let x342 := x341 + p29
  let x343 := p25 + p56
  let x344 := x338 - x343
  let x345 := p16 - p22
  let x346 := p90 - p92
  let x347 := p37 - p15
  let x348 := x313 - p53
  let x349 := p4 - x335
  let x350 := p72 - x340
  let x351 := p0 + x331
  let x352 := x344 - p78
  let x353 := p18 + x327
  let x354 := p7 + p14
  let x355 := x347 - x354
  let x356 := x355 - x352
  let x357 := p60 - x320
  let x358 := p35 - x357
  let x359 := x358 - p6
  let x360 := x307 - p11
  let x361 := p44 - p83
  let x362 := x361 - p85
  let x363 := x348 - p91
  let x364 := p64 - x342
  let x365 := x364 - p3
  let x366 := p88 + p56
  let x367 := x346 - x366
  let x368 := p54 - p39
  let x369 := x368 - x333
  let x370 := x369 - x349
  let x371 := x370 + x350
  let x372 := x351 - x371
  let x373 := x337 - p84
  let x374 := x373 + x356
  let x375 := x365 - x374
  let x376 := x351 - p59
  let x377 := x376 + p6
  let x378 := x316 - p89
  let x379 := x378 + x326
  let x380 := p51 + p57
  let x381 := x380 - x308
  let x382 := x345 - p65
  let x383 := x382 + x367
  let x384 := p62 + x381
  let x385 := x359 - p2
  let x386 := p10 + x338
  let x387 := x386 - x346
  let x388 := p34 + x360
  let x389 := p58 - x385
  let x390 := x353 - p55
  let x391 := x390 + x363
  let x392 := x391 + x385
  let x393 := p9 - p29
  let x394 := x393 - x328
  let x395 := x394 + x344
  let x396 := p33 + x362
  let x397 := x396 + x383
  let x398 := x310 - p27
  let x399 := x398 + p22
  let x400 := p1 - p47
  let x401 := x400 + p5
  let x402 := x401 + x329
  let x403 := p26 - x379
  let x404 := x403 + x389
  let x405 := p12 - p32
  let x406 := x405 + x323
  let x407 := x406 - x337
  let x408 := x407 - x363
  let x409 := x372 - x392
  let x410 := p82 + x321
  let x411 := x410 - p70
  let x412 := x411 - x353
  let x413 := x412 + x389
  let x414 := x331 - x372
  let x415 := p41 + p3
  let x416 := x415 + x347
  let x417 := x416 + p75
  let x418 := x417 - x395
  let x419 := x375 - x397
  let x420 := p50 - p71
  let x421 := x420 - x320
  let x422 := x421 + x333
  let x423 := x422 - x362
  let x424 := p79 - x375
  let x425 := x424 + p75
  let x426 := p49 - x332
  let x427 := x426 - x383
  let x428 := x379 + x388
  let x429 := p87 + p31
  let x430 := x429 + x348
  let x431 := x430 + p22
  let x432 := x431 + x365
  let x433 := x350 - x359
  let x434 := x433 + x392
  let x435 := x327 + x342
  let x436 := p38 + p66
  let x437 := x436 + p86
  let x438 := x437 + x360
  let x439 := x438 + x381
  let x440 := p37 - p83
  let x441 := x440 - p14
  let x442 := x441 + x345
  let x443 := x442 - x387
  let x444 := x443 + x399
  let x445 := p13 - p76
  let x446 := x445 + x377
  let x447 := x446 - x402
  let x448 := x384 + x387
  let x449 := x384 + x402
  let x450 := x388 + x395
  let x451 := x356 - p80
  let x452 := x451 + x397
  let x453 := x452 + x399
  let x454 := p42 - p35
  let x455 := x454 + x349
  let x456 := x455 - p85
  let x457 := x456 + x377
  let x458 := x335 + x367
  ⟨x458, x352, x457, x453, x450, x449, x448, x447, x444, x439, x340, x435, x434, x432, x428, x427, x425, x423, x419, x418, x414, x413, x409, x408, x404⟩

def product (a b : Nat → Int) : Mat :=
  ⟨a 0 * b 0 + a 1 * b 5 + a 2 * b 10 + a 3 * b 15 + a 4 * b 20,
   a 0 * b 1 + a 1 * b 6 + a 2 * b 11 + a 3 * b 16 + a 4 * b 21,
   a 0 * b 2 + a 1 * b 7 + a 2 * b 12 + a 3 * b 17 + a 4 * b 22,
   a 0 * b 3 + a 1 * b 8 + a 2 * b 13 + a 3 * b 18 + a 4 * b 23,
   a 0 * b 4 + a 1 * b 9 + a 2 * b 14 + a 3 * b 19 + a 4 * b 24,
   a 5 * b 0 + a 6 * b 5 + a 7 * b 10 + a 8 * b 15 + a 9 * b 20,
   a 5 * b 1 + a 6 * b 6 + a 7 * b 11 + a 8 * b 16 + a 9 * b 21,
   a 5 * b 2 + a 6 * b 7 + a 7 * b 12 + a 8 * b 17 + a 9 * b 22,
   a 5 * b 3 + a 6 * b 8 + a 7 * b 13 + a 8 * b 18 + a 9 * b 23,
   a 5 * b 4 + a 6 * b 9 + a 7 * b 14 + a 8 * b 19 + a 9 * b 24,
   a 10 * b 0 + a 11 * b 5 + a 12 * b 10 + a 13 * b 15 + a 14 * b 20,
   a 10 * b 1 + a 11 * b 6 + a 12 * b 11 + a 13 * b 16 + a 14 * b 21,
   a 10 * b 2 + a 11 * b 7 + a 12 * b 12 + a 13 * b 17 + a 14 * b 22,
   a 10 * b 3 + a 11 * b 8 + a 12 * b 13 + a 13 * b 18 + a 14 * b 23,
   a 10 * b 4 + a 11 * b 9 + a 12 * b 14 + a 13 * b 19 + a 14 * b 24,
   a 15 * b 0 + a 16 * b 5 + a 17 * b 10 + a 18 * b 15 + a 19 * b 20,
   a 15 * b 1 + a 16 * b 6 + a 17 * b 11 + a 18 * b 16 + a 19 * b 21,
   a 15 * b 2 + a 16 * b 7 + a 17 * b 12 + a 18 * b 17 + a 19 * b 22,
   a 15 * b 3 + a 16 * b 8 + a 17 * b 13 + a 18 * b 18 + a 19 * b 23,
   a 15 * b 4 + a 16 * b 9 + a 17 * b 14 + a 18 * b 19 + a 19 * b 24,
   a 20 * b 0 + a 21 * b 5 + a 22 * b 10 + a 23 * b 15 + a 24 * b 20,
   a 20 * b 1 + a 21 * b 6 + a 22 * b 11 + a 23 * b 16 + a 24 * b 21,
   a 20 * b 2 + a 21 * b 7 + a 22 * b 12 + a 23 * b 17 + a 24 * b 22,
   a 20 * b 3 + a 21 * b 8 + a 22 * b 13 + a 23 * b 18 + a 24 * b 23,
   a 20 * b 4 + a 21 * b 9 + a 22 * b 14 + a 23 * b 19 + a 24 * b 24⟩

theorem entry0 (a b : Nat → Int) : (circuit a b).c0 = (product a b).c0 := by
  unfold circuit product
  dsimp only
  grind

theorem entry1 (a b : Nat → Int) : (circuit a b).c1 = (product a b).c1 := by
  unfold circuit product
  dsimp only
  grind

theorem entry2 (a b : Nat → Int) : (circuit a b).c2 = (product a b).c2 := by
  unfold circuit product
  dsimp only
  grind

theorem entry3 (a b : Nat → Int) : (circuit a b).c3 = (product a b).c3 := by
  unfold circuit product
  dsimp only
  grind

theorem entry4 (a b : Nat → Int) : (circuit a b).c4 = (product a b).c4 := by
  unfold circuit product
  dsimp only
  grind

theorem entry5 (a b : Nat → Int) : (circuit a b).c5 = (product a b).c5 := by
  unfold circuit product
  dsimp only
  grind

theorem entry6 (a b : Nat → Int) : (circuit a b).c6 = (product a b).c6 := by
  unfold circuit product
  dsimp only
  grind

theorem entry7 (a b : Nat → Int) : (circuit a b).c7 = (product a b).c7 := by
  unfold circuit product
  dsimp only
  grind

theorem entry8 (a b : Nat → Int) : (circuit a b).c8 = (product a b).c8 := by
  unfold circuit product
  dsimp only
  grind

theorem entry9 (a b : Nat → Int) : (circuit a b).c9 = (product a b).c9 := by
  unfold circuit product
  dsimp only
  grind

theorem entry10 (a b : Nat → Int) : (circuit a b).c10 = (product a b).c10 := by
  unfold circuit product
  dsimp only
  grind

theorem entry11 (a b : Nat → Int) : (circuit a b).c11 = (product a b).c11 := by
  unfold circuit product
  dsimp only
  grind

theorem entry12 (a b : Nat → Int) : (circuit a b).c12 = (product a b).c12 := by
  unfold circuit product
  dsimp only
  grind

theorem entry13 (a b : Nat → Int) : (circuit a b).c13 = (product a b).c13 := by
  unfold circuit product
  dsimp only
  grind

theorem entry14 (a b : Nat → Int) : (circuit a b).c14 = (product a b).c14 := by
  unfold circuit product
  dsimp only
  grind

theorem entry15 (a b : Nat → Int) : (circuit a b).c15 = (product a b).c15 := by
  unfold circuit product
  dsimp only
  grind

theorem entry16 (a b : Nat → Int) : (circuit a b).c16 = (product a b).c16 := by
  unfold circuit product
  dsimp only
  grind

theorem entry17 (a b : Nat → Int) : (circuit a b).c17 = (product a b).c17 := by
  unfold circuit product
  dsimp only
  grind

theorem entry18 (a b : Nat → Int) : (circuit a b).c18 = (product a b).c18 := by
  unfold circuit product
  dsimp only
  grind

theorem entry19 (a b : Nat → Int) : (circuit a b).c19 = (product a b).c19 := by
  unfold circuit product
  dsimp only
  grind

theorem entry20 (a b : Nat → Int) : (circuit a b).c20 = (product a b).c20 := by
  unfold circuit product
  dsimp only
  grind

theorem entry21 (a b : Nat → Int) : (circuit a b).c21 = (product a b).c21 := by
  unfold circuit product
  dsimp only
  grind

theorem entry22 (a b : Nat → Int) : (circuit a b).c22 = (product a b).c22 := by
  unfold circuit product
  dsimp only
  grind

theorem entry23 (a b : Nat → Int) : (circuit a b).c23 = (product a b).c23 := by
  unfold circuit product
  dsimp only
  grind

theorem entry24 (a b : Nat → Int) : (circuit a b).c24 = (product a b).c24 := by
  unfold circuit product
  dsimp only
  grind

theorem congrArg25 (x y : Mat)
    (h0 : x.c0 = y.c0)
    (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3)
    (h4 : x.c4 = y.c4)
    (h5 : x.c5 = y.c5)
    (h6 : x.c6 = y.c6)
    (h7 : x.c7 = y.c7)
    (h8 : x.c8 = y.c8)
    (h9 : x.c9 = y.c9)
    (h10 : x.c10 = y.c10)
    (h11 : x.c11 = y.c11)
    (h12 : x.c12 = y.c12)
    (h13 : x.c13 = y.c13)
    (h14 : x.c14 = y.c14)
    (h15 : x.c15 = y.c15)
    (h16 : x.c16 = y.c16)
    (h17 : x.c17 = y.c17)
    (h18 : x.c18 = y.c18)
    (h19 : x.c19 = y.c19)
    (h20 : x.c20 = y.c20)
    (h21 : x.c21 = y.c21)
    (h22 : x.c22 = y.c22)
    (h23 : x.c23 = y.c23)
    (h24 : x.c24 = y.c24)
    : x = y := by
  cases x
  cases y
  simp_all

theorem correct (a b : Nat → Int) : circuit a b = product a b := by
  exact congrArg25 (circuit a b) (product a b) (entry0 a b) (entry1 a b) (entry2 a b) (entry3 a b) (entry4 a b) (entry5 a b) (entry6 a b) (entry7 a b) (entry8 a b) (entry9 a b) (entry10 a b) (entry11 a b) (entry12 a b) (entry13 a b) (entry14 a b) (entry15 a b) (entry16 a b) (entry17 a b) (entry18 a b) (entry19 a b) (entry20 a b) (entry21 a b) (entry22 a b) (entry23 a b) (entry24 a b)

#print axioms correct
end R10
