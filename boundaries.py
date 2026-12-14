"""List independent, tileable-complement hole masks, one per rectangle symmetry orbit."""
from functools import cache
import sys


def orbit(s, w, l):
    def transform(a, b, transpose):
        result = 0
        for i in range(w*l):
            if s >> i & 1:
                x, y = abs(i % w - a), abs(i // w - b)
                result |= 1 << (x*l+y if transpose else y*w+x)
        return result
    return {transform(a, b, t) for a in (0, w-1) for b in (0, l-1)
            for t in range(1 + (w == l))}


def representatives(w, l):
    n = w*l

    @cache
    def tileable(free):
        if not free:
            return True
        i = (free & -free).bit_length()-1
        return any(free >> j & 1 and (j != i+1 or j % w) and
                   tileable(free ^ (1 << i) ^ (1 << j))
                   for j in (i+1, i+w))

    def visit(i, mask):
        if i == n:
            if tileable(((1 << n)-1) ^ mask) and mask == min(orbit(mask, w, l)):
                yield mask
            return
        yield from visit(i+1, mask)
        if not (i % w and mask >> (i-1) & 1 or i >= w and mask >> (i-w) & 1):
            yield from visit(i+1, mask | (1 << i))

    yield from visit(0, 0)


if __name__ == '__main__':
    w, l = map(int, sys.argv[1:])
    masks = list(representatives(w, l))
    print(len(masks), 'orbits covering', sum(len(orbit(s, w, l)) for s in masks),
          'boundaries', file=sys.stderr)
    for s in sorted(masks, key=int.bit_count, reverse=True):
        print(s)
