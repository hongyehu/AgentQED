"""Small exact binary linear algebra helpers using integer bit vectors."""

def basis(words):
    pivots = {}
    for x in words:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return pivots

def nontrivial(x, pivots):
    while x and x.bit_length() in pivots:
        x ^= pivots[x.bit_length()]
    return bool(x)

def xor_bits(indices):
    x = 0
    for i in indices:
        x ^= 1 << i
    return x

def bits(word):
    while word:
        b = word & -word
        yield b.bit_length()-1
        word ^= b
