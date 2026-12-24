#include <stdio.h>
#define MAX 10
/* a comment */
static int foo(const char *s, struct bar *b) {
  if (s == NULL) return -1; // line
  printf("x %d\n", MAX);
  return b->n + 'c';
}
typedef struct { int a; } T;
