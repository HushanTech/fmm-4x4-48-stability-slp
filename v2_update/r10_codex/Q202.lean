import Init
namespace R10Q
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

/- Each register holds the numerator of its rational value. -/
def numerators (a b : Nat → Int) : Mat :=
  let x32 := a 4 + a 7
  let x33 := a 10 + a 14
  let x34 := a 0 + a 3
  let x35 := x33
  let x36 := 2 * a 10 - x35
  let x37 := x32 + x34
  let x38 := x36 - 2 * a 2
  let x39 := x37
  let x40 := x39 - 2 * x32
  let x57 := b 2 - b 14
  let x58 := b 7 + b 11
  let x59 := b 0 - b 12
  let x60 := b 5 - b 7
  let x61 := x57 + x59
  let x62 := x60
  let x63 := x61
  let x64 := 2 * b 4 + x62
  let x65 := x63 - 2 * x57
  let x82 := a 13 + a 1
  let x83 := x35 - 2 * a 13
  let x84 := 2 * a 12 + x40
  let x85 := 2 * a 1 + x39
  let x86 := 2 * a 3 + x38
  let x87 := x39 - 2 * a 8
  let x88 := a 9 - x82
  let x89 := 2 * a 15 + x84
  let x90 := x86 - x84
  let x91 := a 6 - a 5
  let x92 := x35 - 2 * a 6
  let x93 := a 6 - a 7
  let x94 := x87 - 2 * a 11
  let x95 := x40 + x85
  let x96 := x90 - x87
  let x97 := x83 - x36
  let x98 := a 5 - x82
  let x99 := x94 - 2 * x88
  let x100 := x36 + x96
  let x101 := x86 - x36
  let x102 := x89 + x99
  let x103 := x39 - 2 * x91
  let x104 := x38 - x96
  let x105 := x103 - x40
  let x106 := x35 - 2 * x93
  let x107 := x92 + 2 * x98
  let x108 := x38 - x107
  let x109 := x99 + x107
  let x110 := x106 - x90
  let x111 := x83 + x109
  let x112 := x87 - x106
  let x113 := x103 - x109
  let x114 := x113 - x36
  let x115 := x89 - x110
  let x116 := x89 - x111
  let x117 := x85 + x109
  let x118 := x35 + x113
  let x119 := x40 + x110
  let x120 := x92 - x117
  let x121 := x84 - x112
  let x122 := x86 - x112
  let x123 := x94 - x111
  let x124 := x38 + x117
  let x125 := x121 - x92
  let x126 := x94 + x122
  let x127 := x35 + x121
  let x128 := x39 - x122
  let x177 := 2 * b 8 - x63
  let x178 := 2 * x58 + x62
  let x179 := 2 * b 1 + x63
  let x180 := 2 * b 3 - x65
  let x181 := x177 - x65
  let x182 := x180 - 2 * b 15
  let x183 := b 6 - b 14
  let x184 := x179 - 2 * b 13
  let x185 := b 10 + b 6
  let x186 := b 8 - b 11
  let x187 := x64 - 2 * b 12
  let x188 := x186 - b 10
  let x189 := x187 - x62
  let x190 := x178 - 2 * b 11
  let x191 := x63 - 2 * x185
  let x192 := 2 * b 6 + x190
  let x193 := 2 * b 14 - x192
  let x194 := x191 - x65
  let x195 := b 9 + x186
  let x196 := x180 + x193
  let x197 := x187 + x196
  let x198 := x184 - 2 * x195
  let x199 := x65 - x197
  let x200 := x198 - x178
  let x201 := x192 - 2 * x188
  let x202 := x179 + x196
  let x203 := x193 + x202
  let x204 := x197 - x182
  let x205 := x64 - x201
  let x206 := x182 - x198
  let x207 := x201 - x200
  let x208 := x192 + x202
  let x209 := x191 + x200
  let x210 := x209 - x64
  let x211 := x184 + x207
  let x212 := x177 + x200
  let x213 := 2 * x183 + x203
  let x214 := x207 - x182
  let x215 := x203 - x197
  let x216 := x190 + x212
  let x217 := x192 + x209
  let x218 := x184 - x215
  let x219 := x212 - x62
  let x220 := x63 + x215
  let x221 := x215 - x196
  let x222 := x64 + x221
  let x223 := x221 - x62
  let p0 := x95 * x222
  let p1 := x93 * x211
  let p2 := x114 * x188
  let p3 := x96 * x177
  let p4 := x123 * x183
  let p5 := x115 * b 13
  let p6 := x124 * x217
  let p7 := a 11 * x204
  let p8 := x103 * x202
  let p9 := a 13 * x58
  let p10 := x126 * x218
  let p11 := x84 * x180
  let p12 := x97 * b 11
  let p13 := x100 * b 8
  let p14 := x113 * x201
  let p15 := a 15 * b 15
  let p16 := x121 * x191
  let p17 := x119 * b 1
  let p18 := x110 * x179
  let p19 := x128 * x220
  let p20 := x101 * x195
  let p21 := x87 * x197
  let p22 := x108 * x216
  let p23 := x91 * x213
  let p24 := x111 * x193
  let p25 := a 1 * x223
  let p26 := x125 * x194
  let p27 := x85 * x221
  let p28 := x105 * x208
  let p29 := x104 * x181
  let p30 := a 7 * x214
  let p31 := x122 * x215
  let p32 := x116 * b 14
  let p33 := x86 * x198
  let p34 := x99 * x187
  let p35 := a 8 * x199
  let p36 := x98 * x219
  let p37 := x107 * x212
  let p38 := x120 * x210
  let p39 := x106 * x207
  let p40 := a 12 * b 3
  let p41 := a 3 * x206
  let p42 := x118 * x205
  let p43 := x83 * x178
  let p44 := x102 * b 12
  let p45 := x88 * x189
  let p46 := x127 * x185
  let p47 := x117 * x209
  let x320 := p24 - 2 * p4
  let x321 := p37 - 2 * p36
  let x322 := p31 + p19
  let x323 := x322 - x321
  let x324 := 2 * p45 + p34
  let x325 := p27 - 2 * p25
  let x326 := 2 * p13 - p3
  let x327 := x326 - x320
  let x328 := p43 - 2 * p12
  let x329 := p8 + 2 * p23
  let x330 := x329 - 2 * p20
  let x331 := x330 - p33
  let x332 := x328 - p21
  let x333 := x332 + 2 * p35
  let x334 := x323 + x320
  let x335 := x334 - x325
  let x336 := p12 + 2 * p9
  let x337 := x333 + x329
  let x338 := x337 + x324
  let x339 := x335 + x333
  let x340 := 2 * p40 + x336
  let x341 := x327 - x331
  let x342 := x341 - x328
  let x343 := p18 + x342
  let x344 := x343 + x335
  let x345 := x344 - 2 * p17
  let x346 := x338 - x323
  let x347 := p11 - 2 * x340
  let x348 := x347 - x338
  let x349 := x339 + 2 * x336
  let x350 := 2 * p46 + p26
  let x351 := p26 - p16
  let x352 := x351 - x324
  let x353 := x346 + x345
  let x354 := x348 + x321
  let x355 := x354 - x352
  let x356 := x355 + x349
  let x357 := x356 + x327
  let x358 := x357 + x350
  let x359 := x353 + x352
  let x360 := x359 + x331
  let x361 := p0 - 2 * p25
  let x362 := x361 + x357
  let x363 := p14 + x358
  let x364 := x363 - x348
  let x365 := x360 - x358
  let x366 := x362 + x360
  let x367 := p39 + x355
  let x368 := x367 + x325
  let x369 := x339 - x353
  let x370 := x349 + x346
  let x371 := x362 - p47
  let x372 := x371 - x342
  let x373 := 2 * p15 + x340
  let x374 := 2 * p32 + x350
  let x375 := x374 + 2 * p4
  let x376 := 2 * p5 + x344
  let x377 := 2 * p44 - x366
  let x378 := x377 - 2 * p45
  let x379 := 2 * p7 + x370
  let x380 := x379 - 2 * p35
  let x381 := p10 + x369
  let x382 := x381 - p19
  let x383 := 2 * p30 - x368
  let x384 := 2 * p1 + x368
  let x385 := x384 + x365
  let x386 := x369 + p38
  let x387 := x386 - x372
  let x388 := x364 + p42
  let x389 := 2 * p41 + x361
  let x390 := x389 - 2 * p20
  let x391 := x365 - p28
  let x392 := 2 * p23 - x391
  let x393 := p6 + x372
  let x394 := 2 * p2 + x364
  let x395 := x394 - x370
  let x396 := 2 * p36 + p22
  let x397 := x396 - x345
  let x398 := x366 - p29
  let x399 := x398 - 2 * p13
  let x416 := x399 + x397
  let x417 := x395 - x392
  let x418 := x393 + x417
  let x419 := x418 - x416
  let x420 := x416 - x390
  let x421 := x387 + x388
  let x422 := x382 + x385
  let x423 := x378 + x388
  let x424 := x376 + x385
  let x425 := x375 - x417
  ⟨x399, x397, x419, x420, x421, x385, x392, x383, x388, x422, x395, x380, x423, x424, x425, x373⟩

def scaledProduct (a b : Nat → Int) : Mat :=
  ⟨4 * (a 0 * b 0 + a 1 * b 4 + a 2 * b 8 + a 3 * b 12),
   4 * (a 0 * b 1 + a 1 * b 5 + a 2 * b 9 + a 3 * b 13),
   4 * (a 0 * b 2 + a 1 * b 6 + a 2 * b 10 + a 3 * b 14),
   4 * (a 0 * b 3 + a 1 * b 7 + a 2 * b 11 + a 3 * b 15),
   4 * (a 4 * b 0 + a 5 * b 4 + a 6 * b 8 + a 7 * b 12),
   4 * (a 4 * b 1 + a 5 * b 5 + a 6 * b 9 + a 7 * b 13),
   4 * (a 4 * b 2 + a 5 * b 6 + a 6 * b 10 + a 7 * b 14),
   4 * (a 4 * b 3 + a 5 * b 7 + a 6 * b 11 + a 7 * b 15),
   4 * (a 8 * b 0 + a 9 * b 4 + a 10 * b 8 + a 11 * b 12),
   4 * (a 8 * b 1 + a 9 * b 5 + a 10 * b 9 + a 11 * b 13),
   4 * (a 8 * b 2 + a 9 * b 6 + a 10 * b 10 + a 11 * b 14),
   4 * (a 8 * b 3 + a 9 * b 7 + a 10 * b 11 + a 11 * b 15),
   4 * (a 12 * b 0 + a 13 * b 4 + a 14 * b 8 + a 15 * b 12),
   4 * (a 12 * b 1 + a 13 * b 5 + a 14 * b 9 + a 15 * b 13),
   4 * (a 12 * b 2 + a 13 * b 6 + a 14 * b 10 + a 15 * b 14),
   2 * (a 12 * b 3 + a 13 * b 7 + a 14 * b 11 + a 15 * b 15)⟩

theorem entry0 (a b : Nat → Int) : (numerators a b).c0 = (scaledProduct a b).c0 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry1 (a b : Nat → Int) : (numerators a b).c1 = (scaledProduct a b).c1 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry2 (a b : Nat → Int) : (numerators a b).c2 = (scaledProduct a b).c2 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry3 (a b : Nat → Int) : (numerators a b).c3 = (scaledProduct a b).c3 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry4 (a b : Nat → Int) : (numerators a b).c4 = (scaledProduct a b).c4 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry5 (a b : Nat → Int) : (numerators a b).c5 = (scaledProduct a b).c5 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry6 (a b : Nat → Int) : (numerators a b).c6 = (scaledProduct a b).c6 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry7 (a b : Nat → Int) : (numerators a b).c7 = (scaledProduct a b).c7 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry8 (a b : Nat → Int) : (numerators a b).c8 = (scaledProduct a b).c8 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry9 (a b : Nat → Int) : (numerators a b).c9 = (scaledProduct a b).c9 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry10 (a b : Nat → Int) : (numerators a b).c10 = (scaledProduct a b).c10 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry11 (a b : Nat → Int) : (numerators a b).c11 = (scaledProduct a b).c11 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry12 (a b : Nat → Int) : (numerators a b).c12 = (scaledProduct a b).c12 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry13 (a b : Nat → Int) : (numerators a b).c13 = (scaledProduct a b).c13 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry14 (a b : Nat → Int) : (numerators a b).c14 = (scaledProduct a b).c14 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem entry15 (a b : Nat → Int) : (numerators a b).c15 = (scaledProduct a b).c15 := by
  unfold numerators scaledProduct
  dsimp only
  grind

theorem assemble (x y : Mat)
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
    : x = y := by
  cases x
  cases y
  simp_all

theorem correct (a b : Nat → Int) : numerators a b = scaledProduct a b := by
  exact assemble (numerators a b) (scaledProduct a b) (entry0 a b) (entry1 a b) (entry2 a b) (entry3 a b) (entry4 a b) (entry5 a b) (entry6 a b) (entry7 a b) (entry8 a b) (entry9 a b) (entry10 a b) (entry11 a b) (entry12 a b) (entry13 a b) (entry14 a b) (entry15 a b)

#print axioms correct
end R10Q
